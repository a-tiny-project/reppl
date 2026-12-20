module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Dual.Admissibility
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Carrier.Reduce
public import Probability.Analysis.Real.Calculus
public import Probability.Analysis.Real.Composition
public import Probability.Analysis.Real.Sided
public import Probability.Real.Grind.Basic
public import Probability.Analysis.Exponential.Derivative
public import Probability.Analysis.Sqrt
public import Probability.Analysis.Logarithm.Derivative
public import Probability.Analysis.Trigonometric
public import Probability.Analysis.Arctangent.Function
public import Probability.Analysis.Gaussian.Cdf.Logarithm
public import Probability.Analysis.Gaussian.Curve
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Dual

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Reduce

variable {side : Side}

def ScalarJetRelated (side : Side) (curve : selection.Carrier → selection.Carrier)
    (jet : selection.Carrier × selection.Carrier) : Prop :=
  curve zero = jet.1 ∧ HasDerivativeOn side curve zero jet.2

def NonnegativeJetRelated (side : Side) (curve : selection.Carrier → NNReal)
    (jet : selection.Carrier × selection.Carrier) : Prop :=
  ScalarJetRelated side (fun step => (curve step).val) jet

def RefinedJetRelated (side : Side) (domain : Domain)
    (curve : selection.Carrier → base.Refined domain)
    (jet : base.Refined domain × selection.Carrier) : Prop :=
  curve zero = jet.1 ∧ HasDerivativeOn side (fun step => (curve step).val) zero jet.2

theorem Relation.RelatedReal.all_iff_scalar {curve : selection.Carrier → (ty% ℝ).denote base}
    {jet : Core.Jet.denote base} :
    RelatedReal side .all (some .all) curve jet ↔
      ScalarJetRelated side (fun step => (curve step).val) (jet.1.val, jet.2.val) :=
  Iff.rfl

theorem Relation.RelatedReal.nonneg_iff_scalar {primal : Domain}
    {curve : selection.Carrier → (ty% ℝ≥0).denote base}
    {jet : (Core.dualReal .nonneg (some primal)).denote base} :
    RelatedReal side .nonneg (some primal) curve jet ↔
      NonnegativeJetRelated side curve (jet.1.val, jet.2.val) :=
  Iff.rfl

theorem Relation.RelatedReal.positive_iff_scalar
    {curve : selection.Carrier → (Ty.real .positive).denote base}
    {jet : (Core.dualTy (.real .positive)).denote base} :
    RelatedReal side .positive (some .positive) curve jet ↔
      RefinedJetRelated side .positive curve (jet.1, jet.2.val) :=
  ⟨fun related => ⟨Subtype.ext related.1, related.2⟩,
    fun related => ⟨congrArg Subtype.val related.1, related.2⟩⟩

theorem Relation.RelatedReal.nonzero_iff_scalar
    {curve : selection.Carrier → (Ty.real .nonzero).denote base}
    {jet : (Core.dualTy (.real .nonzero)).denote base} :
    RelatedReal side .nonzero (some .nonzero) curve jet ↔
      RefinedJetRelated side .nonzero curve (jet.1, jet.2.val) :=
  ⟨fun related => ⟨Subtype.ext related.1, related.2⟩,
    fun related => ⟨congrArg Subtype.val related.1, related.2⟩⟩

theorem Relation.RelatedReal.aboveMinusOne_iff_scalar
    {curve : selection.Carrier → (Ty.real .aboveMinusOne).denote base}
    {jet : (Core.dualTy (.real .aboveMinusOne)).denote base} :
    RelatedReal side .aboveMinusOne (some .aboveMinusOne) curve jet ↔
      RefinedJetRelated side .aboveMinusOne curve (jet.1, jet.2.val) :=
  ⟨fun related => ⟨Subtype.ext related.1, related.2⟩,
    fun related => ⟨congrArg Subtype.val related.1, related.2⟩⟩

def projectJet {domain : Domain} (jet : (Core.JetAt domain).denote base) :
    selection.Carrier × selection.Carrier :=
  (jet.1.val, jet.2.val)

theorem Relation.RelatedReal.some_iff_scalar {domain primal : Domain}
    {curve : selection.Carrier → (Ty.real domain).denote base}
    {jet : (Core.JetAt primal).denote base} :
    RelatedReal side domain (some primal) curve jet ↔
      ScalarJetRelated side (fun step => (curve step).val) (projectJet jet) :=
  Iff.rfl

def embedJet (jet : selection.Carrier × selection.Carrier) : Core.Jet.denote base :=
  (⟨jet.1, True.intro⟩, ⟨jet.2, True.intro⟩)

theorem projectJet_embed (jet : selection.Carrier × selection.Carrier) :
    projectJet (embedJet jet) = jet :=
  rfl

theorem projectJet_injective {domain : Domain} {left right : (Core.JetAt domain).denote base}
    (same : projectJet left = projectJet right) : left = right :=
  Prod.ext (Subtype.ext (congrArg Prod.fst same)) (Subtype.ext (congrArg Prod.snd same))

theorem ScalarJetRelated.congr_near {curve other : selection.Carrier → selection.Carrier}
    {jet : selection.Carrier × selection.Carrier} (agree : Relation.AgreeNear side curve other)
    (related : ScalarJetRelated side curve jet) : ScalarJetRelated side other jet :=
  ⟨agree.at_zero.symm.trans related.1, related.2.congr_near_zero agree⟩

theorem positive_near {curve : selection.Carrier → selection.Carrier} {slope : selection.Carrier}
    (differentiable : HasDerivativeOn side curve zero slope) (positive : lt zero (curve zero)) :
    NearZeroOn side fun step => lt zero (curve step) := by
  classical
  obtain ⟨radius, radiusPositive, close⟩ := differentiable.continuous _ positive
  refine ⟨radius, radiusPositive, fun step small => ?_⟩
  show lt zero (curve (side.along step))
  by_cases atZero : step = zero
  · rw [atZero, side.along_zero]
    exact positive
  · have near : lt (neg (curve zero)) (sub (curve (add zero (side.along step))) (curve zero)) :=
      (abs_lt.mp (close step atZero small)).1
    have shifted := add_lt_add_right (curve zero) near
    rwa [add_comm (neg (curve zero)) (curve zero), add_neg, sub_add_cancel, zero_add]
      at shifted

theorem const_slope (value : selection.Carrier) :
    HasDerivativeOn side (fun _ => value) zero (selection.ofRat 0) := by
  rw [ofRat_zero]
  exact hasDerivativeOn_const value zero

theorem realLt_true {left right : selection.Carrier} (less : lt left right) :
    base.lt left right = true :=
  @decide_eq_true _ (Classical.propDecidable _) less

theorem realLt_false {left right : selection.Carrier} (notLess : ¬lt left right) :
    base.lt left right = false :=
  @decide_eq_false _ (Classical.propDecidable _) notLess

noncomputable def guardJet (jet : selection.Carrier × selection.Carrier) :
    (Core.dualTy (ty% Unit ⊕ ℝ>0)).denote base :=
  match (base.classify .positive) jet.1 with
  | .inl _ => .inl ()
  | .inr value => .inr (value, ⟨jet.2, True.intro⟩)

noncomputable def classifyNonzeroJet (jet : selection.Carrier × selection.Carrier) :
    (Core.dualTy (.sum .unit (.real .nonzero))).denote base :=
  match (base.classify .nonzero) jet.1 with
  | .inl _ => .inl ()
  | .inr value => .inr (value, ⟨jet.2, True.intro⟩)

noncomputable def classifyAboveMinusOneJet (jet : selection.Carrier × selection.Carrier) :
    (Core.dualTy (.sum .unit (.real .aboveMinusOne))).denote base :=
  match (base.classify .aboveMinusOne) jet.1 with
  | .inl _ => .inl ()
  | .inr value => .inr (value, ⟨jet.2, True.intro⟩)

noncomputable def classifyNNRealJet (jet : selection.Carrier × selection.Carrier) :
    (Core.dualTy (.sum .unit (.real .nonneg))).denote base :=
  match (base.classify .nonneg) jet.1 with
  | .inl _ => .inl ()
  | .inr value => .inr (value, ⟨jet.2, True.intro⟩)

noncomputable def nnrealSqrtJet (jet : selection.Carrier × selection.Carrier) :
    selection.Carrier × selection.Carrier :=
  (Subtype.val ((UnaryOp.eval base (.sqrt (d := .nonneg) rfl))
      ((fun x => (⟨base.clamp x, base.clamp_mem x⟩ : base.Refined .nonneg)) jet.1)),
    match (base.classify .positive) jet.1 with
    | .inl _ => selection.ofRat 0
    | .inr root =>
        div jet.2
          (add ((UnaryOp.eval base (.sqrt (d := .positive) rfl)) root).val
            ((UnaryOp.eval base (.sqrt (d := .positive) rfl)) root).val))

theorem literal_relatedAt :
    {place : LiteralPlace} →
      {ty : Ty} →
      (kind : LiteralForm place ty) →
      (entry : place = .entry) →
      (value : kind.Carrier) →
      Relation.Related side ty (fun _ => kind.denote base value)
        ((kind.dualAt entry).denote base (kind.jetAt entry value))
  | _, _, .bool, _, value => ⟨Relation.LocallyConstant.const value, rfl⟩
  | _, _, .nat, _, value => ⟨Relation.LocallyConstant.const value, rfl⟩
  | _, _, .real .all, _, value => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, _, .real .nonneg, _, value => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, _, .real .positive, _, value => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, _, .real .nonzero, _, value => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, _, .real .aboveMinusOne, _, value => ⟨rfl, const_slope (selection.ofRat value.val)⟩
  | _, _, .real .unitInterval, _, value => ⟨Relation.LocallyConstant.const _, rfl⟩
  | _, _, .index _, _, value => ⟨Relation.LocallyConstant.const value, rfl⟩
  | _, _, .product left right, _, value =>
      ⟨literal_relatedAt left rfl value.1, literal_relatedAt right rfl value.2⟩
  | _, _, .tensor _ element, _, value =>
      fun index => by
        show Relation.Related side _ _
          ((element.dualAt rfl).denote base
            ((Shape.Curried.map (element.jetAt rfl) value).apply index))
        rw [Shape.Curried.apply_map]
        exact literal_relatedAt element rfl (value.apply index)
  | _, _, .atom, entry, _ => nomatch entry
termination_by structural _ _ kind => kind

theorem lift_constant {Sorts : Type} {signature : Probability.Signature Sorts}
    {Field : ∀ sort, signature.Ctor sort → Type}
    {relation : ∀ sort ctor, (selection.Carrier → Field sort ctor) → Field sort ctor → Prop}
    (constant : ∀ sort ctor field, relation sort ctor (fun _ => field) field) :
    ∀ {sort : Sorts} (tree : Probability.Tree signature Field sort),
      Probability.Tree.Lift relation
        (Probability.Tree.mapFields (fun _ _ field _ => field) tree) tree := by
  intro sort tree
  induction tree with
  | node ctor field children induction => exact .node ctor (constant _ ctor field) induction

theorem indexList_related (shape : Shape) (value : (Ty.list (.index shape)).denote base) :
    Relation.Related side (.list (.index shape)) (fun _ => value) value := by
  refine ⟨Probability.Tree.mapFields (fun _ _ field _ => field) value,
    NearZeroOn.of_forall fun _ => ?_, lift_constant (fun sort ctor field => ?_) value⟩
  · dsimp only
    rw [Probability.Tree.mapFields_mapFields]
    exact (Probability.Tree.mapFields_identity value).symm
  · cases sort with
    | succ sort => exact ctor.elim0
    | zero =>
        rcases ctor with ⟨ctor, bound⟩
        cases ctor with
        | zero => exact ⟨Relation.LocallyConstant.const _, rfl⟩
        | succ ctor =>
            cases ctor with
            | zero => exact ⟨Relation.LocallyConstant.const _, rfl⟩
            | succ ctor =>
                change ctor + 2 < 2 at bound
                omega

@[trust_claim] theorem literal_related {ty : Ty} (kind : LiteralForm .entry ty)
    (value : kind.Carrier) :
    Relation.Related side ty (fun _ => kind.denote base value)
      (kind.dual.denote base (kind.jet value)) :=
  literal_relatedAt kind rfl value

@[trust_claim] theorem literalForm_related {context : Ctx} :
    {ty : Ty} →
      (form : LiteralForm .top ty) →
      (value : form.Carrier) →
      (environment : Env base context) →
      Relation.Related side ty (fun _ => form.denote base value)
        ((form.dualValue value).eval base (form.dualValue_admitted value) environment)
  | _, .bool, value, _ => by
      simp only [LiteralForm.dualValue, phrase_eval]
      exact ⟨Relation.LocallyConstant.const value, rfl⟩
  | _, .nat, value, _ => by
      simp only [LiteralForm.dualValue, phrase_eval]
      exact ⟨Relation.LocallyConstant.const value, rfl⟩
  | _, .atom, value, _ => by
      simp only [LiteralForm.dualValue, phrase_eval]
      exact ⟨Relation.LocallyConstant.const value, rfl⟩
  | _, .real domain, value, _ => by
      cases domain <;> simp only [LiteralForm.dualValue, phrase_eval]
      all_goals first
        | exact ⟨rfl, const_slope (selection.ofRat value.val)⟩
        | exact ⟨Relation.LocallyConstant.const _, rfl⟩
  | _, .index shape, value, _ => by
      simp only [LiteralForm.dualValue, phrase_eval]
      exact ⟨Relation.LocallyConstant.const value, rfl⟩
  | _, .tensor shape element, value, _ => by
      simp only [LiteralForm.dualValue, phrase_eval]
      intro index
      change Relation.Related side _ _ (element.dual.denote base
        ((Shape.Curried.map element.jet value).apply index))
      rw [Shape.Curried.apply_map]
      exact literal_related element (value.apply index)

namespace Related

variable {first second : selection.Carrier → selection.Carrier}
variable {firstJet secondJet : selection.Carrier × selection.Carrier}

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.real_add
    (firstRelated : ScalarJetRelated side first firstJet)
    (secondRelated : ScalarJetRelated side second secondJet) :
    ScalarJetRelated side (fun step => add (first step) (second step))
      (add firstJet.1 secondJet.1, add firstJet.2 secondJet.2) :=
  ⟨congr (congrArg add firstRelated.1) secondRelated.1,
    hasDerivativeOn_add firstRelated.2 secondRelated.2⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.real_sub
    (firstRelated : ScalarJetRelated side first firstJet)
    (secondRelated : ScalarJetRelated side second secondJet) :
    ScalarJetRelated side (fun step => sub (first step) (second step))
      (sub firstJet.1 secondJet.1, sub firstJet.2 secondJet.2) :=
  ⟨(congr (congrArg sub firstRelated.1) secondRelated.1 : sub (first zero) (second zero) =
      sub firstJet.1 secondJet.1),
    hasDerivativeOn_sub firstRelated.2 secondRelated.2⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.real_mul
    (firstRelated : ScalarJetRelated side first firstJet)
    (secondRelated : ScalarJetRelated side second secondJet) :
    ScalarJetRelated side (fun step => mul (first step) (second step))
      (mul firstJet.1 secondJet.1,
        add (mul firstJet.2 secondJet.1) (mul firstJet.1 secondJet.2)) := by
  refine ⟨congr (congrArg mul firstRelated.1) secondRelated.1, ?_⟩
  have slope := hasDerivativeOn_mul firstRelated.2 secondRelated.2
  rw [firstRelated.1, secondRelated.1] at slope
  exact slope

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.real_neg
    (related : ScalarJetRelated side first firstJet) :
    ScalarJetRelated side (fun step => neg (first step)) (neg firstJet.1, neg firstJet.2) :=
  ⟨congrArg neg related.1, hasDerivativeOn_neg related.2⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.realLt
    (firstRelated : ScalarJetRelated side first firstJet)
    (secondRelated : ScalarJetRelated side second secondJet) (distinct : first zero ≠ second zero) :
    Relation.Related side (ty% 𝔹) (fun step => base.lt (first step) (second step))
      (base.lt firstJet.1 secondJet.1) := by
  refine ⟨?_, congr (congrArg base.lt firstRelated.1) secondRelated.1⟩
  rcases lt_or_lt_of_ne distinct with below | above
  · refine (positive_near (hasDerivativeOn_sub secondRelated.2 firstRelated.2)
        (sub_positive_iff.mpr below)).mono
      fun step stays => ?_
    show base.lt (first step) (second step) = base.lt (first zero) (second zero)
    rw [realLt_true (sub_positive_iff.mp stays), realLt_true below]
  · refine (positive_near (hasDerivativeOn_sub firstRelated.2 secondRelated.2)
        (sub_positive_iff.mpr above)).mono
      fun step stays => ?_
    show base.lt (first step) (second step) = base.lt (first zero) (second zero)
    rw [realLt_false (fun less => lt_irrefl _ (lt_trans less (sub_positive_iff.mp stays))),
      realLt_false (fun less => lt_irrefl _ (lt_trans less above))]

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.toPositive
    {first : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side first jet)
    (site : first zero ≠ zero ∨ Relation.LocallyConstant side first) :
    Relation.Related side (ty% Unit ⊕ ℝ>0) (fun step => (base.classify .positive) (first step))
      (guardJet jet) := by
  classical
  obtain ⟨atZero, slope⟩ := related
  by_cases positive : lt zero (first zero)
  · have jetPositive : lt zero jet.1 := by rw [← atZero]; exact positive
    have near := positive_near slope positive
    unfold guardJet
    rw [Carrier.Uniform.toPositive_of_positive jetPositive]
    refine ⟨fun step => if stays : lt zero (first step) then ⟨first step, stays⟩
      else ⟨jet.1, jetPositive⟩, near.mono fun step stays => ?_, ?_, ?_⟩
    · dsimp only
      rw [Carrier.Uniform.toPositive_of_positive stays, dite_eq_left_of_eq_true (eq_true stays)]
    · dsimp only
      split <;> first | exact atZero | rfl
    · refine slope.congr_near_zero (near.mono fun step stays => ?_)
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true stays)]
  · have jetNotPositive : ¬lt zero jet.1 := by rw [← atZero]; exact positive
    unfold guardJet
    rw [Carrier.Uniform.toPositive_of_not_positive jetNotPositive]
    have stays : NearZeroOn side fun step => ¬lt zero (first step) := by
      rcases site with nonzero | constant
      · have negative : lt (first zero) zero := (lt_or_lt_of_ne nonzero).resolve_right positive
        exact (positive_near (hasDerivativeOn_neg slope) (neg_positive_iff.mpr negative)).mono
          fun _ below above => lt_irrefl _ (lt_trans above (neg_positive_iff.mp below))
      · exact constant.mono fun _ equal above => positive (by rwa [equal] at above)
    exact ⟨fun _ => (), stays.mono fun _ notPositive => Carrier.Uniform.toPositive_of_not_positive notPositive,
      Relation.LocallyConstant.const (), rfl⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.classify_inr {holds : selection.Carrier → Prop}
    {first : selection.Carrier → selection.Carrier} (atZero : holds (first zero))
    (near : NearZeroOn side fun step => holds (first step)) :
    ∃ branch : selection.Carrier → { value // holds value },
      Relation.AgreeNear side (fun step => classify holds (first step))
          (fun step => Sum.inr (branch step)) ∧
        branch zero = ⟨first zero, atZero⟩ ∧
        Relation.AgreeNear side first (fun step => (branch step).val) := by
  classical
  refine ⟨fun step => if stays : holds (first step) then ⟨first step, stays⟩
      else ⟨first zero, atZero⟩, near.mono fun step stays => ?_, ?_,
    near.mono fun step stays => ?_⟩
  · show classify holds (first step) = Sum.inr (dite _ _ _)
    rw [classify_of_holds stays, dite_eq_left_of_eq_true (eq_true stays)]
  · show dite _ _ _ = _
    rw [dite_eq_left_of_eq_true (eq_true atZero)]
  · show first step = (dite _ _ _ : { value // holds value }).val
    rw [dite_eq_left_of_eq_true (eq_true stays)]

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.classify_inl {holds : selection.Carrier → Prop}
    {first : selection.Carrier → selection.Carrier}
    (near : NearZeroOn side fun step => ¬holds (first step)) :
    Relation.AgreeNear side (fun step => classify holds (first step)) (fun _ => Sum.inl ()) :=
  near.mono fun _ outside => classify_of_not_holds outside

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.above_near
    {first : selection.Carrier → selection.Carrier} {slope level : selection.Carrier}
    (differentiable : HasDerivativeOn side first zero slope) (above : lt level (first zero)) :
    NearZeroOn side fun step => lt level (first step) :=
  (positive_near (hasDerivativeOn_sub differentiable (hasDerivativeOn_const level zero))
      (sub_positive_iff.mpr above)).mono
    fun _ stays => sub_positive_iff.mp stays

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.below_near
    {first : selection.Carrier → selection.Carrier} {slope level : selection.Carrier}
    (differentiable : HasDerivativeOn side first zero slope) (below : lt (first zero) level) :
    NearZeroOn side fun step => lt (first step) level :=
  (positive_near (hasDerivativeOn_sub (hasDerivativeOn_const level zero) differentiable)
      (sub_positive_iff.mpr below)).mono
    fun _ stays => sub_positive_iff.mp stays

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.classifyNonzero
    {first : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side first jet)
    (site : first zero ≠ zero ∨ Relation.LocallyConstant side first) :
    Relation.Related side (.sum .unit (.real .nonzero))
      (fun step => (base.classify .nonzero) (first step)) (classifyNonzeroJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  unfold classifyNonzeroJet
  by_cases nonzero : first zero ≠ zero
  · have jetNonzero : jet.1 ≠ zero := by rw [← atZero]; exact nonzero
    have near : NearZeroOn side fun step => first step ≠ zero := by
      rcases lt_or_lt_of_ne nonzero with negative | positive
      · exact (Relation.Related.below_near slope negative).mono fun _ below vanished =>
          lt_irrefl zero (by rwa [vanished] at below)
      · exact (Relation.Related.above_near slope positive).mono fun _ above vanished =>
          lt_irrefl zero (by rwa [vanished] at above)
    rw [show (base.classify .nonzero) jet.1 = .inr ⟨jet.1, jetNonzero⟩
        from classify_of_holds (holds := (· ≠ zero)) jetNonzero]
    obtain ⟨branch, agree, start, values⟩ := Relation.Related.classify_inr (holds := (· ≠ zero)) nonzero near
    exact ⟨branch, agree, (congrArg Subtype.val start).trans atZero, slope.congr_near_zero values⟩
  · have jetZero : ¬jet.1 ≠ zero := by rw [← atZero]; exact nonzero
    have constant := site.resolve_left nonzero
    rw [show (base.classify .nonzero) jet.1 = .inl ()
        from classify_of_not_holds (holds := (· ≠ zero)) jetZero]
    exact ⟨fun _ => (),
      Relation.Related.classify_inl (holds := (· ≠ zero))
        (constant.mono fun _ equal => by rwa [equal]),
      Relation.LocallyConstant.const (), rfl⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.classifyAboveMinusOne
    {first : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side first jet)
    (site : first zero ≠ (selection.ofRat (-1)) ∨ Relation.LocallyConstant side first) :
    Relation.Related side (.sum .unit (.real .aboveMinusOne))
      (fun step => (base.classify .aboveMinusOne) (first step)) (classifyAboveMinusOneJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  unfold classifyAboveMinusOneJet
  by_cases above : lt (selection.ofRat (-1)) (first zero)
  · have jetAbove : lt (selection.ofRat (-1)) jet.1 := by rw [← atZero]; exact above
    rw [show (base.classify .aboveMinusOne) jet.1 = .inr ⟨jet.1, jetAbove⟩
        from classify_of_holds jetAbove]
    obtain ⟨branch, agree, start, values⟩ :=
      Relation.Related.classify_inr (holds := lt (selection.ofRat (-1))) above (Relation.Related.above_near slope above)
    exact ⟨branch, agree, (congrArg Subtype.val start).trans atZero, slope.congr_near_zero values⟩
  · have jetBelow : ¬lt (selection.ofRat (-1)) jet.1 := by rw [← atZero]; exact above
    rw [show (base.classify .aboveMinusOne) jet.1 = .inl () from classify_of_not_holds jetBelow]
    have stays : NearZeroOn side fun step => ¬lt (selection.ofRat (-1)) (first step) := by
      rcases site with distinct | constant
      · exact (Relation.Related.below_near slope
            ((lt_or_lt_of_ne distinct).resolve_right above)).mono
          fun _ below over => lt_irrefl _ (lt_trans over below)
      · exact constant.mono fun _ equal over => above (by rwa [equal] at over)
    exact ⟨fun _ => (), Relation.Related.classify_inl (holds := lt (selection.ofRat (-1))) stays,
      Relation.LocallyConstant.const (), rfl⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.classifyNNReal
    {first : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side first jet)
    (site : first zero ≠ zero ∨ Relation.LocallyConstant side first) :
    Relation.Related side (.sum .unit (.real .nonneg))
      (fun step => (base.classify .nonneg) (first step)) (classifyNNRealJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  unfold classifyNNRealJet
  have inside_related : le zero (first zero) →
      NearZeroOn side (fun step => le zero (first step)) →
      Relation.Related side (.sum .unit (.real .nonneg))
        (fun step => (base.classify .nonneg) (first step)) (match (base.classify .nonneg) jet.1 with
        | .inl _ => .inl ()
        | .inr value => .inr (value, ⟨jet.2, True.intro⟩)) := fun inside near => by
    have jetInside : le zero jet.1 := by rw [← atZero]; exact inside
    rw [show (base.classify .nonneg) jet.1 = .inr ⟨jet.1, jetInside⟩
        from classify_of_holds jetInside]
    obtain ⟨branch, agree, start, values⟩ := Relation.Related.classify_inr (holds := le zero) inside near
    exact ⟨branch, agree, (congrArg Subtype.val start).trans atZero, slope.congr_near_zero values⟩
  have outside_related : ¬le zero (first zero) →
      NearZeroOn side (fun step => ¬le zero (first step)) →
      Relation.Related side (.sum .unit (.real .nonneg))
        (fun step => (base.classify .nonneg) (first step)) (match (base.classify .nonneg) jet.1 with
        | .inl _ => .inl ()
        | .inr value => .inr (value, ⟨jet.2, True.intro⟩)) := fun outside near => by
    have jetOutside : ¬le zero jet.1 := by rw [← atZero]; exact outside
    rw [show (base.classify .nonneg) jet.1 = .inl () from classify_of_not_holds jetOutside]
    exact ⟨fun _ => (), Relation.Related.classify_inl (holds := le zero) near,
      Relation.LocallyConstant.const (), rfl⟩
  rcases site with nonzero | constant
  · rcases lt_or_lt_of_ne nonzero with negative | positive
    · exact outside_related (not_le_of_lt negative)
        ((Relation.Related.below_near slope negative).mono fun _ below => not_le_of_lt below)
    · exact inside_related (le_of_lt positive)
        ((Relation.Related.above_near slope positive).mono fun _ above => le_of_lt above)
  · by_cases inside : le zero (first zero)
    · exact inside_related inside (constant.mono fun _ equal => by rwa [equal])
    · exact outside_related inside (constant.mono fun _ equal => by rwa [equal])

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.natFloor
    {first : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side first jet)
    (offGrid : ∀ n : Nat, first zero ≠ (fun n : Nat => base.rat (n : Rat)) (n + 1)) :
    Relation.Related side (ty% ℕ) (fun step => base.natFloor (first step))
      (base.natFloor jet.1) := by
  obtain ⟨atZero, slope⟩ := related
  refine ⟨?_, congrArg base.natFloor atZero⟩
  obtain ⟨below, least⟩ :=
    (natFloor_eq_iff (first zero) (Carrier.Base.natFloor (first zero))).mp rfl
  have under : NearZeroOn side fun step =>
    BelowSucc (first step) (Carrier.Base.natFloor (first zero)) :=
    (positive_near (hasDerivativeOn_sub (hasDerivativeOn_const _ zero) slope)
        (sub_positive_iff.mpr below)).mono
      fun _ stays => sub_positive_iff.mp stays
  show NearZeroOn side fun step =>
    Carrier.Base.natFloor (first step) = Carrier.Base.natFloor (first zero)
  cases floor : Carrier.Base.natFloor (first zero) with
  | zero =>
      rw [floor] at under
      exact under.mono fun _ stays =>
        (natFloor_eq_iff _ 0).mpr ⟨stays, fun _ less => absurd less (Nat.not_lt_zero _)⟩
  | succ k =>
      rw [floor] at under least
      have reached : le ((fun n : Nat => base.rat (n : Rat)) (k + 1)) (first zero) := by
        rcases le_total (first zero) ((fun n : Nat => base.rat (n : Rat)) (k + 1)) with atMost | atLeast
        · exact Classical.byContradiction fun failed =>
            least k (Nat.lt_succ_self k) ⟨atMost, failed⟩
        · exact atLeast
      have above : lt ((fun n : Nat => base.rat (n : Rat)) (k + 1)) (first zero) :=
        (lt_or_lt_of_ne (offGrid k)).resolve_left fun less => not_le_of_lt less reached
      have over : NearZeroOn side fun step =>
        lt ((fun n : Nat => base.rat (n : Rat)) (k + 1)) (first step) :=
        (positive_near (hasDerivativeOn_sub slope (hasDerivativeOn_const _ zero))
            (sub_positive_iff.mpr above)).mono
          fun _ stays => sub_positive_iff.mp stays
      refine (under.and over).mono fun step bounds =>
        (natFloor_eq_iff _ (k + 1)).mpr ⟨bounds.1, fun m less fallen => ?_⟩
      have atMost : le (selection.ofRat ((m + 1 : Nat) : Rat))
          ((fun n : Nat => base.rat (n : Rat)) (k + 1)) :=
        (ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (by omega))
      exact lt_irrefl _ (lt_trans (lt_of_lt_of_le fallen atMost) bounds.2)

end Related

noncomputable def clampJet (jet : selection.Carrier × selection.Carrier) :
    selection.Carrier × selection.Carrier :=
  match base.lt (selection.ofRat 0) jet.1 with
  | true => jet
  | false =>
      match base.lt jet.1 (selection.ofRat 0) with
      | true => (selection.ofRat 0, selection.ofRat 0)
      | false =>
          match base.lt (selection.ofRat 0) jet.2 with
          | true => jet
          | false => (selection.ofRat 0, selection.ofRat 0)

@[trust_claim] theorem clampJet_positive {jet : selection.Carrier × selection.Carrier}
    (positive : lt zero jet.1) : clampJet jet = jet := by
  unfold clampJet
  rw [ofRat_zero, realLt_true positive]

@[trust_claim] theorem clampJet_negative {jet : selection.Carrier × selection.Carrier}
    (negative : lt jet.1 zero) : clampJet jet = (selection.ofRat 0, selection.ofRat 0) := by
  unfold clampJet
  rw [ofRat_zero, realLt_false (fun less => lt_irrefl _ (lt_trans less negative)),
    realLt_true negative]

@[trust_claim] theorem clampJet_rising {jet : selection.Carrier × selection.Carrier}
    (tie : jet.1 = zero) (rising : lt zero jet.2) : clampJet jet = jet := by
  unfold clampJet
  rw [ofRat_zero, tie, realLt_false (lt_irrefl zero), realLt_true rising]

@[trust_claim] theorem clampJet_flat {jet : selection.Carrier × selection.Carrier}
    (tie : jet.1 = zero) (flat : ¬lt zero jet.2) :
    clampJet jet = (selection.ofRat 0, selection.ofRat 0) := by
  unfold clampJet
  rw [ofRat_zero, tie, realLt_false (lt_irrefl zero), realLt_false flat]

@[trust_claim] theorem rising_near {curve : selection.Carrier → selection.Carrier}
    {slope : selection.Carrier} (differentiable : HasDerivativeOn .right curve zero slope)
    (vanishes : curve zero = zero) (rising : lt zero slope) :
    NearZeroOn .right fun step => le zero (curve step) := by
  classical
  obtain ⟨radius, radiusPositive, close⟩ := differentiable slope rising
  refine ⟨radius, radiusPositive, fun step small => ?_⟩
  show le zero (curve (abs step))
  by_cases atZero : step = zero
  · rw [atZero, abs_zero, vanishes]
    exact le_refl zero
  · have near : lt (neg slope) (sub (secant curve zero (abs step)) slope) :=
      (abs_lt.mp (close step atZero small)).1
    have secantPositive : lt zero (secant curve zero (abs step)) := by real_grind
    have reached : abs step ≠ zero := Side.right.along_nonzero atZero
    have scaled : mul (abs step) (secant curve zero (abs step)) = curve (abs step) := by
      rw [secant, mul_div_cancel _ reached, vanishes, sub_zero, zero_add]
    rw [← scaled]
    exact mul_nonnegative (abs_nonnegative step) (le_of_lt secantPositive)

@[trust_claim] theorem clamp_flat {curve : selection.Carrier → selection.Carrier}
    {slope : selection.Carrier} (differentiable : HasDerivativeOn .right curve zero slope)
    (vanishes : curve zero = zero) (flat : ¬lt zero slope) :
    HasDerivativeOn .right (fun step => NNReal.toReal (NNReal.ofReal (curve step))) zero zero := by
  classical
  intro epsilon positive
  obtain ⟨radius, radiusPositive, close⟩ := differentiable epsilon positive
  refine ⟨radius, radiusPositive, fun step nonzero small => ?_⟩
  have distance : lt (abs (sub (div (sub (curve (add zero (abs step))) (curve zero)) (abs step))
      slope)) epsilon := close step nonzero small
  have atZero : NNReal.toReal (NNReal.ofReal (curve zero)) = zero := by
    rw [vanishes, NNReal.toReal_ofReal (le_refl zero)]
  show lt (abs (sub (div (sub (NNReal.toReal (NNReal.ofReal (curve (add zero (abs step)))))
    (NNReal.toReal (NNReal.ofReal (curve zero)))) (abs step)) zero)) epsilon
  rw [atZero, sub_zero, sub_zero, zero_add]
  rw [vanishes, sub_zero, zero_add] at distance
  have nonpositive : le slope zero := by
    rcases lt_trichotomy slope zero with below | equal | above
    · exact le_of_lt below
    · rw [equal]
      exact le_refl zero
    · exact absurd above flat
  by_cases nonnegative : le zero (curve (abs step))
  · rw [NNReal.toReal_ofReal nonnegative]
    have quotient : le zero (div (curve (abs step)) (abs step)) :=
      div_nonnegative nonnegative (abs_nonnegative step)
    rw [abs_of_nonnegative quotient]
    have below := (abs_lt.mp distance).2
    real_grind
  · rw [NNReal.ofReal_of_not_nonnegative nonnegative, NNReal.toReal_zero, zero_div, abs_zero]
    exact positive

noncomputable def logNormalCdfSlope (x : selection.Carrier) : selection.Carrier :=
  Probability.Analysis.exp (sub
    (sub (neg (div (mul x x) (selection.ofRat 2)))
      (div
        (Probability.Analysis.Logarithm.logIntegral
          (mul (selection.ofRat 2) Probability.Analysis.pi))
        (selection.ofRat 2)))
    (Probability.Analysis.Gaussian.logCdf x))

theorem logNormalCdfSlope_eq (x : selection.Carrier) :
    logNormalCdfSlope x =
      div (Probability.Analysis.Gaussian.density zero one x).toReal
        (Probability.Analysis.Gaussian.cdf x) := by
  have quotient : ∀ first second : selection.Carrier,
      div (Probability.Analysis.exp first) (Probability.Analysis.exp second) =
        Probability.Analysis.exp (sub first second) := fun first second => by
    rw [sub_eq_add_neg, Probability.Analysis.exp_add, Probability.Analysis.exp_neg,
      div_eq_mul_inverse]
  rw [Probability.Analysis.Gaussian.density_exp zero one x one_positive,
    show Probability.Analysis.Gaussian.cdf x =
      Probability.Analysis.exp (Probability.Analysis.Gaussian.logCdf x)
      from (Probability.Analysis.exp_log _ (Probability.Analysis.Gaussian.cdf_positive x)).symm,
    quotient]
  unfold logNormalCdfSlope Probability.Analysis.Gaussian.logDensity
  rw [sub_zero, mul_one, mul_one, one_add_one]

namespace Related

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.to_nnreal
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) (nonzero : curve zero ≠ zero) :
    NonnegativeJetRelated side (fun step => NNReal.ofReal (curve step)) (clampJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  rcases lt_or_lt_of_ne nonzero with negative | positive
  · rw [clampJet_negative (by rw [← atZero]; exact negative), ofRat_zero]
    have vanishes : Relation.AgreeNear side (fun _ => zero)
        (fun step => NNReal.toReal (NNReal.ofReal (curve step))) :=
      (positive_near (hasDerivativeOn_neg slope) (neg_positive_iff.mpr negative)).mono
        fun _ below =>
          ((congrArg NNReal.toReal
              (NNReal.ofReal_of_not_nonnegative (not_le_of_lt (neg_positive_iff.mp below)))).trans
            NNReal.toReal_zero).symm
    exact ⟨vanishes.at_zero.symm, (hasDerivativeOn_const zero zero).congr_near_zero vanishes⟩
  · rw [clampJet_positive (by rw [← atZero]; exact positive)]
    have keeps : Relation.AgreeNear side curve
        (fun step => NNReal.toReal (NNReal.ofReal (curve step))) :=
      (positive_near slope positive).mono fun _ above =>
        (NNReal.toReal_ofReal (le_of_lt above)).symm
    exact ⟨keeps.at_zero.symm.trans atZero, slope.congr_near_zero keeps⟩

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.to_nnreal_vanishing
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) (constant : Relation.LocallyConstant side curve)
    (vanishes : curve zero = zero) :
    NonnegativeJetRelated side (fun step => NNReal.ofReal (curve step)) (clampJet jet) := by
  have still : HasDerivativeOn side curve zero zero :=
    (hasDerivativeOn_const (curve zero) zero).congr_near_zero
      (constant.mono fun _ equal => equal.symm)
  have flat : jet.2 = zero := approaches_unique related.2 still
  rw [clampJet_flat (related.1.symm.trans vanishes)
      (by rw [flat]; exact lt_irrefl zero), ofRat_zero]
  have clamped : Relation.AgreeNear side (fun _ => zero)
      (fun step => NNReal.toReal (NNReal.ofReal (curve step))) := constant.mono fun step equal => by
    show zero = NNReal.toReal (NNReal.ofReal (curve step))
    rw [equal, vanishes, NNReal.toReal_ofReal (le_refl zero)]
  exact ⟨clamped.at_zero.symm, (hasDerivativeOn_const zero zero).congr_near_zero clamped⟩

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.to_nnreal_tie
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated .right curve jet) (tie : curve zero = zero) :
    NonnegativeJetRelated .right (fun step => NNReal.ofReal (curve step)) (clampJet jet) := by
  obtain ⟨atZero, slope⟩ := related
  have primal : jet.1 = zero := atZero.symm.trans tie
  have clampedZero : NNReal.toReal (NNReal.ofReal (curve zero)) = zero := by
    rw [tie, NNReal.toReal_ofReal (le_refl zero)]
  by_cases rising : lt zero jet.2
  · rw [clampJet_rising primal rising]
    have keeps : Relation.AgreeNear .right curve
        (fun step => NNReal.toReal (NNReal.ofReal (curve step))) :=
      (rising_near slope tie rising).mono fun _ nonnegative =>
        (NNReal.toReal_ofReal nonnegative).symm
    exact ⟨clampedZero.trans primal.symm, slope.congr_near_zero keeps⟩
  · rw [clampJet_flat primal rising, ofRat_zero]
    exact ⟨clampedZero, clamp_flat slope tie rising⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.nnreal_to_real
    {curve : selection.Carrier → NNReal} {dual : selection.Carrier × selection.Carrier}
    (related : NonnegativeJetRelated side curve dual) :
    ScalarJetRelated side (fun step => NNReal.toReal (curve step)) dual :=
  related

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.positiveToReal_eval
    {curve : selection.Carrier → (ty% ℝ>0).denote base}
    {dual : base.Refined .positive × selection.Carrier}
    (related : RefinedJetRelated side .positive curve dual) :
    ScalarJetRelated side (fun step => Subtype.val (curve step)) (Subtype.val dual.1, dual.2) :=
  ⟨congrArg Subtype.val related.1, related.2⟩

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.positiveToNNReal_eval
    {curve : selection.Carrier → (ty% ℝ>0).denote base}
    {dual : base.Refined .positive × selection.Carrier}
    (related : RefinedJetRelated side .positive curve dual) :
    NonnegativeJetRelated side
      (fun step =>
        (UnaryOp.eval base (.widen (d := .positive) (e := .nonneg)
              (by decide))) (curve step))
      (Subtype.val dual.1, dual.2) :=
  ⟨congrArg Subtype.val related.1, related.2⟩

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.positive_ne_zero
    {value : selection.Carrier} (positive : lt zero value) : value ≠ zero :=
  fun vanished => lt_irrefl zero (vanished ▸ positive)

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.quotient_slope
    (first firstSlope secondSlope : selection.Carrier) {second : selection.Carrier}
    (nonzero : second ≠ zero) :
    div (sub (mul firstSlope second) (mul first secondSlope)) (mul second second) =
      div (sub firstSlope (mul (div first second) secondSlope)) second := by
  have square : mul second second ≠ zero := fun vanished =>
    nonzero ((mul_eq_zero_iff.mp vanished).elim id id)
  apply mul_right_cancel_of_nonzero square
  rw [div_mul_cancel _ square, ← mul_assoc (div _ second), div_mul_cancel _ nonzero, sub_mul,
    mul_assoc (div first second), mul_comm secondSlope second, ← mul_assoc (div first second),
    div_mul_cancel _ nonzero]

/-- A refined value at a divisor's domain is nonzero. -/
theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.refined_ne_zero {domain : Domain}
    (le : domain ≤ .nonzero) (value : base.Refined domain) : value.val ≠ zero := by
  cases domain
  case positive => exact Relation.Related.positive_ne_zero value.property
  case nonzero => exact value.property
  all_goals simp [LE.le, Domain.leb] at le

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.real_div
    {numerator divisor : selection.Carrier → selection.Carrier}
    {numeratorJet divisorJet : selection.Carrier × selection.Carrier}
    (numeratorRelated : ScalarJetRelated side numerator numeratorJet)
    (divisorRelated : ScalarJetRelated side divisor divisorJet) (nonzero : divisorJet.1 ≠ zero) :
    ScalarJetRelated side (fun step => div (numerator step) (divisor step))
      (div numeratorJet.1 divisorJet.1,
        div (sub numeratorJet.2 (mul (div numeratorJet.1 divisorJet.1) divisorJet.2))
          divisorJet.1) := by
  refine ⟨(congr (congrArg div numeratorRelated.1) divisorRelated.1 : div (numerator zero)
        (divisor zero) = div numeratorJet.1 divisorJet.1),
    ?_⟩
  have slope := hasDerivativeOn_div numeratorRelated.2 divisorRelated.2
    (fun vanished => nonzero (divisorRelated.1.symm.trans vanished))
  rw [numeratorRelated.1, divisorRelated.1, Relation.Related.quotient_slope _ _ _ nonzero] at slope
  exact slope

variable {first second : selection.Carrier → (ty% ℝ>0).denote base}
variable {firstJet secondJet : base.Refined .positive × selection.Carrier}

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.positiveToNonzero_eval
    {curve : selection.Carrier → base.Refined .positive}
    {dual : base.Refined .positive × selection.Carrier}
    (related : RefinedJetRelated side .positive curve dual) :
    RefinedJetRelated side .nonzero
      (fun step =>
        UnaryOp.eval base (.widen (d := .positive) (e := .nonzero)
            (by decide)) (curve step))
      (UnaryOp.eval base (.widen (d := .positive) (e := .nonzero) (by decide)) dual.1, dual.2) :=
  ⟨by
      apply Subtype.ext
      change (curve zero).val = dual.1.val
      exact congrArg (fun value : base.Refined .positive => value.val) related.1, related.2⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.nonzeroToReal_eval
    {curve : selection.Carrier → (Ty.real .nonzero).denote base}
    {dual : base.Refined .nonzero × selection.Carrier}
    (related : RefinedJetRelated side .nonzero curve dual) :
    ScalarJetRelated side (fun step => Subtype.val (curve step)) (Subtype.val dual.1, dual.2) :=
  ⟨congrArg Subtype.val related.1, related.2⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.aboveMinusOneToReal_eval
    {curve : selection.Carrier → (Ty.real .aboveMinusOne).denote base}
    {dual : base.Refined .aboveMinusOne × selection.Carrier}
    (related : RefinedJetRelated side .aboveMinusOne curve dual) :
    ScalarJetRelated side (fun step => Subtype.val (curve step)) (Subtype.val dual.1, dual.2) :=
  ⟨congrArg Subtype.val related.1, related.2⟩

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.one_add_positive {value : selection.Carrier}
    (above : lt (selection.ofRat (-1)) value) : lt zero (add (selection.ofRat 1) value) := by
  have shifted := add_lt_add_left (selection.ofRat 1) above
  rwa [← ofRat_add, Rat.add_neg_cancel, ofRat_zero] at shifted

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.log1pAboveMinusOne
    {operand : selection.Carrier → (Ty.real .aboveMinusOne).denote base}
    {jet : base.Refined .aboveMinusOne × selection.Carrier}
    (related : RefinedJetRelated side .aboveMinusOne operand jet) :
    ScalarJetRelated side (fun step => base.log1p (operand step))
      (base.log1p jet.1, div jet.2 (add (selection.ofRat 1) jet.1.val)) := by
  obtain ⟨atZero, slope⟩ := related
  have shifted : HasDerivativeOn side (fun step => add (selection.ofRat 1) (operand step).val) zero
      (add zero jet.2) := hasDerivativeOn_add (hasDerivativeOn_const _ zero) slope
  rw [zero_add] at shifted
  refine ⟨congrArg base.log1p atZero, ?_⟩
  have chain := hasDerivativeOn_comp (outer := Probability.Analysis.Logarithm.logIntegral)
    (inner := fun step => add (selection.ofRat 1) (operand step).val)
    (Probability.Analysis.Logarithm.hasDerivative_log
      (Relation.Related.one_add_positive (operand zero).property))
    shifted
  rw [atZero, mul_comm, ← div_eq_mul_inverse] at chain
  exact chain

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.positiveSqrt
    (related : RefinedJetRelated side .positive first firstJet) :
    RefinedJetRelated side .positive
      (fun step => (UnaryOp.eval base (.sqrt (d := .positive) rfl)) (first step))
      ((UnaryOp.eval base (.sqrt (d := .positive) rfl)) firstJet.1,
        div firstJet.2
          (add ((UnaryOp.eval base (.sqrt (d := .positive) rfl)) firstJet.1).val
            ((UnaryOp.eval base (.sqrt (d := .positive) rfl)) firstJet.1).val)) := by
  refine ⟨congrArg (UnaryOp.eval base (.sqrt (d := .positive) rfl)) related.1, ?_⟩
  have slope : HasDerivativeOn side
      (fun step => (Probability.Analysis.sqrt (NNReal.ofReal (first step).val)).val) zero
      (mul
        (inverse
          (mul (add one one) (Probability.Analysis.sqrt (NNReal.ofReal (first zero).val)).val))
        firstJet.2) :=
    hasDerivativeOn_comp
      (outer := fun value => (Probability.Analysis.sqrt (NNReal.ofReal value)).val)
      (inner := fun step => (first step).val)
      (Probability.Analysis.sqrt_hasDerivative _ (first zero).property) related.2
  rw [related.1, add_mul, one_mul, mul_comm (inverse _) firstJet.2, ← div_eq_mul_inverse] at slope
  exact slope

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.nnrealSqrt {curve : selection.Carrier → NNReal}
    {jet : selection.Carrier × selection.Carrier} (related : NonnegativeJetRelated side curve jet)
    (site : lt zero (NNReal.toReal (curve zero)) ∨ Relation.LocallyConstant side curve) :
    NonnegativeJetRelated side
      (fun step => (UnaryOp.eval base (.sqrt (d := .nonneg) rfl)) (curve step))
      (nnrealSqrtJet jet) := by
  classical
  obtain ⟨atZero, slope⟩ := related
  unfold nnrealSqrtJet
  have primal : NNReal.toReal ((UnaryOp.eval base (.sqrt (d := .nonneg) rfl)) (curve zero)) =
      Subtype.val ((UnaryOp.eval base (.sqrt (d := .nonneg) rfl)) ((fun x => (⟨base.clamp x, base.clamp_mem x⟩ : base.Refined .nonneg)) jet.1)) := by
    rw [← atZero]
    change Domain.realSqrt (curve zero).val =
      Domain.realSqrt (NNReal.ofReal (curve zero).val).val
    exact congrArg Domain.realSqrt (NNReal.toReal_ofReal (curve zero).property).symm
  by_cases positive : lt zero (NNReal.toReal (curve zero))
  · have jetPositive : lt zero jet.1 := by rw [← atZero]; exact positive
    rw [Carrier.Uniform.toPositive_of_positive jetPositive]
    have near := positive_near slope positive
    let branch : selection.Carrier → (ty% ℝ>0).denote base := fun step =>
      if stays : lt zero (NNReal.toReal (curve step)) then ⟨_, stays⟩
      else ⟨jet.1, jetPositive⟩
    have branchRelated : RefinedJetRelated side .positive branch (⟨jet.1, jetPositive⟩, jet.2) :=
      ⟨Subtype.ext (by
          simp only [branch, dite_eq_left_of_eq_true (eq_true positive)]; exact atZero),
        slope.congr_near_zero (near.mono fun step stays => by
          simp only [branch, NNReal.toReal, dite_eq_left_of_eq_true (eq_true stays)])⟩
    refine ⟨primal, (Relation.Related.positiveSqrt branchRelated).2.congr_near_zero
      (near.mono fun step stays => ?_)⟩
    show ((UnaryOp.eval base (.sqrt (d := .positive) rfl)) (branch step)).val = NNReal.toReal ((UnaryOp.eval base (.sqrt (d := .nonneg) rfl)) (curve step))
    simp only [branch, NNReal.toReal, dite_eq_left_of_eq_true (eq_true stays)]
  · have jetOut : ¬lt zero jet.1 := by rw [← atZero]; exact positive
    rw [Carrier.Uniform.toPositive_of_not_positive jetOut]
    have constant := site.resolve_left positive
    exact ⟨primal, (const_slope (NNReal.toReal ((UnaryOp.eval base (.sqrt (d := .nonneg) rfl)) (curve zero)))).congr_near_zero
      (constant.mono fun step equal => by
        show NNReal.toReal ((UnaryOp.eval base (.sqrt (d := .nonneg) rfl)) (curve zero)) =
          NNReal.toReal ((UnaryOp.eval base (.sqrt (d := .nonneg) rfl)) (curve step))
        rw [equal])⟩

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.expPositive
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) :
    RefinedJetRelated side .positive
      (fun step => (fun x => (⟨base.exp x, base.exp_mem x⟩ : base.Refined .positive)) (curve step))
      ((fun x => (⟨base.exp x, base.exp_mem x⟩ : base.Refined .positive)) jet.1,
        mul (Probability.Analysis.exp jet.1) jet.2) := by
  refine ⟨congrArg (fun x => (⟨base.exp x, base.exp_mem x⟩ : base.Refined .positive)) related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Probability.Analysis.exp (curve step)) zero
      (mul (Probability.Analysis.exp (curve zero)) jet.2) :=
    hasDerivativeOn_comp (Probability.Analysis.hasDerivative_exp _) related.2
  rw [related.1] at slope
  exact slope

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.logPositive
    (related : RefinedJetRelated side .positive first firstJet) :
    ScalarJetRelated side (fun step => base.log (first step))
      (base.log firstJet.1, div firstJet.2 firstJet.1.val) := by
  refine ⟨congrArg base.log related.1, ?_⟩
  have slope : HasDerivativeOn side
      (fun step => Probability.Analysis.Logarithm.logIntegral (first step).val) zero
      (mul (inverse (first zero).val) firstJet.2) :=
    hasDerivativeOn_comp (outer := Probability.Analysis.Logarithm.logIntegral)
      (inner := fun step => (first step).val)
      (Probability.Analysis.Logarithm.hasDerivative_log (first zero).property) related.2
  rw [related.1, mul_comm, ← div_eq_mul_inverse] at slope
  exact slope

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.sin
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) :
    ScalarJetRelated side (fun step => base.sin (curve step))
      (base.sin jet.1, mul (Probability.Analysis.cos jet.1) jet.2) := by
  refine ⟨congrArg base.sin related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Probability.Analysis.sin (curve step)) zero
      (mul (Probability.Analysis.cos (curve zero)) jet.2) :=
    hasDerivativeOn_comp (Probability.Analysis.hasDerivative_sin _) related.2
  rw [related.1] at slope
  exact slope

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.cos
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) :
    ScalarJetRelated side (fun step => base.cos (curve step))
      (base.cos jet.1, mul (neg (Probability.Analysis.sin jet.1)) jet.2) := by
  refine ⟨congrArg base.cos related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Probability.Analysis.cos (curve step)) zero
      (mul (neg (Probability.Analysis.sin (curve zero))) jet.2) :=
    hasDerivativeOn_comp (Probability.Analysis.hasDerivative_cos _) related.2
  rw [related.1] at slope
  exact slope

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.atan
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) :
    ScalarJetRelated side (fun step => base.atan (curve step))
      (base.atan jet.1, div jet.2 (add (selection.ofRat 1) (mul jet.1 jet.1))) := by
  refine ⟨congrArg base.atan related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Probability.Analysis.atan (curve step)) zero
      (mul (inverse (add one (mul (curve zero) (curve zero)))) jet.2) :=
    hasDerivativeOn_comp (Probability.Analysis.hasDerivative_atan _) related.2
  rw [related.1, mul_comm, ← div_eq_mul_inverse, ← ofRat_one] at slope
  exact slope

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.logNormalCdf
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) :
    ScalarJetRelated side (fun step => base.logNormalCdf (curve step))
      (base.logNormalCdf jet.1, mul (logNormalCdfSlope jet.1) jet.2) := by
  refine ⟨congrArg base.logNormalCdf related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Probability.Analysis.Gaussian.logCdf (curve step))
      zero
      (mul
        (div (Probability.Analysis.Gaussian.density zero one (curve zero)).toReal
          (Probability.Analysis.Gaussian.cdf (curve zero)))
        jet.2) :=
    hasDerivativeOn_comp (Probability.Analysis.Gaussian.hasDerivative_logCdf _) related.2
  rw [related.1, ← logNormalCdfSlope_eq] at slope
  exact slope

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.hasDerivative_tanh
    (x : selection.Carrier) :
    HasDerivative Carrier.Smooth.tanh x
      (sub one (mul (Carrier.Smooth.tanh x) (Carrier.Smooth.tanh x))) := by
  have expPos : HasDerivative Probability.Analysis.exp x (Probability.Analysis.exp x) :=
    Probability.Analysis.hasDerivative_exp x
  have negId : HasDerivative neg x (neg one) :=
    hasDerivative_neg (hasDerivative_identity x)
  have expNeg : HasDerivative (fun t => Probability.Analysis.exp (neg t)) x
      (mul (Probability.Analysis.exp (neg x)) (neg one)) :=
    hasDerivative_comp (Probability.Analysis.hasDerivative_exp (neg x)) negId
  have numDeriv := hasDerivative_sub expPos expNeg
  have denDeriv := hasDerivative_add expPos expNeg
  have hD : add (Probability.Analysis.exp x) (Probability.Analysis.exp (neg x)) ≠ zero :=
    Carrier.Smooth.tanh_denom_nonzero x
  have quot := hasDerivative_div numDeriv denDeriv hD
  have mulNegOne : mul (Probability.Analysis.exp (neg x)) (neg one) =
      neg (Probability.Analysis.exp (neg x)) := by
    rw [mul_neg, mul_one]
  have hNumDeriv : sub (Probability.Analysis.exp x)
      (mul (Probability.Analysis.exp (neg x)) (neg one)) =
      add (Probability.Analysis.exp x) (Probability.Analysis.exp (neg x)) := by
    rw [mulNegOne, sub_eq_add_neg, neg_neg]
  have hDenDeriv : add (Probability.Analysis.exp x)
      (mul (Probability.Analysis.exp (neg x)) (neg one)) =
      sub (Probability.Analysis.exp x) (Probability.Analysis.exp (neg x)) := by
    rw [mulNegOne, ← sub_eq_add_neg]
  rw [hNumDeriv, hDenDeriv] at quot
  let N := sub (Probability.Analysis.exp x) (Probability.Analysis.exp (neg x))
  let D := add (Probability.Analysis.exp x) (Probability.Analysis.exp (neg x))
  have hDD : mul D D ≠ zero := fun h => (mul_eq_zero_iff.mp h).elim hD hD
  have eqSlope : div (sub (mul D D) (mul N N)) (mul D D) =
      sub one (mul (div N D) (div N D)) := by
    apply mul_right_cancel_of_nonzero hDD
    rw [div_mul_cancel _ hDD, sub_mul one (mul (div N D) (div N D)) (mul D D), one_mul,
      mul_assoc (div N D), ← mul_assoc (div N D) D D, div_mul_cancel N hD, mul_comm N D,
      ← mul_assoc (div N D) D N, div_mul_cancel N hD]
  change HasDerivative (fun t => div (sub (Probability.Analysis.exp t)
      (Probability.Analysis.exp (neg t)))
      (add (Probability.Analysis.exp t) (Probability.Analysis.exp (neg t)))) x
    (sub one (mul (div N D) (div N D)))
  rw [← eqSlope]
  exact quot

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.tanh
    {curve : selection.Carrier → selection.Carrier} {jet : selection.Carrier × selection.Carrier}
    (related : ScalarJetRelated side curve jet) :
    ScalarJetRelated side (fun step => base.tanh (curve step))
      (base.tanh jet.1,
        mul (sub (selection.ofRat 1) (mul (base.tanh jet.1) (base.tanh jet.1))) jet.2) := by
  refine ⟨congrArg base.tanh related.1, ?_⟩
  have slope : HasDerivativeOn side (fun step => Carrier.Smooth.tanh (curve step)) zero
      (mul (sub one (mul (Carrier.Smooth.tanh (curve zero)) (Carrier.Smooth.tanh (curve zero))))
        jet.2) :=
    hasDerivativeOn_comp (Relation.Related.hasDerivative_tanh (curve zero)) related.2
  rw [related.1, ← ofRat_one] at slope
  exact slope

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.interval_to_real
    {interval : selection.Carrier → UnitInterval} {dual : UnitInterval}
    (related : Relation.Related side (ty% 𝕀) interval dual) :
    ScalarJetRelated side (fun step => (interval step).val) (dual.val, selection.ofRat 0) :=
  ⟨congrArg Subtype.val related.2,
    (const_slope (interval zero).val).congr_near_zero
      (related.1.mono fun _ equal => (congrArg Subtype.val equal).symm)⟩

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.interval_to_nnreal
    {interval : selection.Carrier → UnitInterval} {dual : UnitInterval}
    (related : Relation.Related side (ty% 𝕀) interval dual) :
    NonnegativeJetRelated side
      (fun step =>
        (UnaryOp.eval base (.widen (d := .unitInterval) (e := .nonneg)
              (by decide))) (interval step))
      (dual.val, selection.ofRat 0) :=
  Relation.Related.interval_to_real related

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.tensor_index {shape : Shape} {element : Ty}
    {tensor : selection.Carrier → (ty% element^shape).denote base}
    {dualTensor : (Core.dualTy (.tensor shape element)).denote base}
    {index : selection.Carrier → Shape.Index shape} {dualIndex : Shape.Index shape}
    (tensorRelated : Relation.Related side (ty% element^shape) tensor dualTensor)
    (indexRelated : Relation.Related side (ty% Fin shape) index dualIndex) :
    Relation.Related side element (fun step => tensor step (index step))
      (dualTensor dualIndex) := by
  obtain ⟨constant, atZero⟩ := indexRelated
  subst atZero
  exact Relation.Related.congr_near element
    (constant.mono fun step equal => (congrArg (tensor step) equal).symm)
    (tensorRelated (index zero))

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.foldrList {element result : Ty}
    {combine : selection.Carrier → (ty% element → result → result).denote base}
    {dualCombine : (Core.dualTy (.arrow element (.arrow result result))).denote base}
    {initial : selection.Carrier → result.denote base}
    {dualInitial : (Core.dualTy result).denote base}
    (combineRelated : Relation.Related side (ty% element → result → result) combine dualCombine)
    (initialRelated : Relation.Related side result initial dualInitial) :
    {values : selection.Carrier → List (element.denote base)} →
      {dualValues : List ((Core.dualTy element).denote base)} →
      Relation.RelatedList side (Relation.Related side element) values dualValues →
      Relation.Related side result
        (fun step => List.foldr (combine step) (initial step) (values step))
        (List.foldr dualCombine dualInitial dualValues)
  | values, [], near =>
      Relation.Related.congr_near result ((show Relation.AgreeNear side values fun _ => []
            from near).mono
          fun step (atStep : values step = []) => by
            show _ = List.foldr (combine step) (initial step) (values step)
            rw [atStep, List.foldr_nil]) initialRelated
  | values, dualHead :: _, ⟨head, tail, near, headRelated, tailRelated⟩ =>
      Relation.Related.congr_near result (near.mono fun step (atStep : values step =
          head step :: tail step) => by
          show _ = List.foldr (combine step) (initial step) (values step)
          rw [atStep, List.foldr_cons])
        (combineRelated head dualHead headRelated _ _
          (foldrList combineRelated initialRelated tailRelated))

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.foldr {element result : Ty}
    {combine : selection.Carrier → (ty% element → result → result).denote base}
    {dualCombine : (Core.dualTy (.arrow element (.arrow result result))).denote base}
    {initial : selection.Carrier → result.denote base}
    {dualInitial : (Core.dualTy result).denote base}
    (combineRelated : Relation.Related side (ty% element → result → result) combine dualCombine)
    (initialRelated : Relation.Related side result initial dualInitial)
    {values : selection.Carrier → (ty% List element).denote base}
    {dualValues : (Core.dualTy (.list element)).denote base}
    (valuesRelated : Relation.Related side (ty% List element) values dualValues) :
    Relation.Related side result
      (fun step =>
        (Surface.Derived.ListLaw.denoteDecode base element (values step)).foldr (combine step)
          (initial step))
      ((Surface.Derived.ListLaw.denoteDecode base (Core.dualTy element) dualValues).foldr
        dualCombine dualInitial) :=
  Relation.Related.foldrList combineRelated initialRelated
    (Relation.Related.list_decode valuesRelated)

end Related

noncomputable def relativeTangentJet (jet : selection.Carrier × selection.Carrier) :
    selection.Carrier :=
  match (base.classify .nonzero) jet.1 with
  | .inl _ => base.rat 0
  | .inr divisor => base.div jet.2 divisor

theorem relativeTangentJet_of_nonzero {jet : selection.Carrier × selection.Carrier}
    (nonzero : jet.1 ≠ zero) : relativeTangentJet jet = div jet.2 jet.1 := by
  unfold relativeTangentJet
  rw [show (base.classify .nonzero) jet.1 = .inr ⟨jet.1, nonzero⟩
      from classify_of_holds (holds := (· ≠ zero)) nonzero]
  rfl

noncomputable def divClassifiedJet (left right : selection.Carrier × selection.Carrier) :
    selection.Carrier × selection.Carrier :=
  match (base.classify .nonzero) right.1 with
  | .inl _ => (base.rat 0, base.rat 0)
  | .inr divisor =>
      (base.div left.1 divisor,
        base.div (base.div (sub (mul left.2 right.1) (mul left.1 right.2)) divisor) divisor)

theorem divClassifiedJet_eq (left right : selection.Carrier × selection.Carrier) :
    divClassifiedJet left right =
      (div left.1 right.1,
        div (sub (mul left.2 right.1) (mul left.1 right.2)) (mul right.1 right.1)) := by
  unfold divClassifiedJet
  by_cases nonzero : right.1 ≠ zero
  · rw [show (base.classify .nonzero) right.1 = .inr ⟨right.1, nonzero⟩
        from classify_of_holds (holds := (· ≠ zero)) nonzero]
    refine Prod.ext rfl ?_
    show div (div (sub (mul left.2 right.1) (mul left.1 right.2)) right.1) right.1 =
      div (sub (mul left.2 right.1) (mul left.1 right.2)) (mul right.1 right.1)
    rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse, inverse_mul nonzero nonzero,
      mul_assoc]
  · rw [show (base.classify .nonzero) right.1 = .inl ()
        from classify_of_not_holds (holds := (· ≠ zero)) nonzero]
    have vanishes : right.1 = zero := Classical.not_not.mp nonzero
    have nothing : base.rat 0 = zero := ofRat_zero
    show (base.rat 0, base.rat 0) = _
    rw [vanishes, nothing, mul_zero zero, div_zero, div_zero]

noncomputable def reduceJet {shape : Shape} :
    Reduction →
      (Shape.Index shape → selection.Carrier × selection.Carrier) →
      selection.Carrier × selection.Carrier
  | .sum, jets =>
      (reduceScalar .sum fun index => (jets index).1, reduceScalar .sum fun index => (jets index).2)
  | .prod, jets =>
      (reduceScalar .prod fun index => (jets index).1,
        mul (reduceScalar .prod fun index => (jets index).1)
          (reduceScalar .sum fun index => relativeTangentJet (jets index)))
  | .max, jets =>
      (reduceScalar .max fun index => (jets index).1, reduceScalar .max fun index =>
        match base.lt (jets index).1 (reduceScalar .max fun index => (jets index).1) with
        | true => reduceScalar .min fun index => (jets index).2
        | false => (jets index).2)
  | .min, jets =>
      (reduceScalar .min fun index => (jets index).1, reduceScalar .min fun index =>
        match base.lt (reduceScalar .min fun index => (jets index).1) (jets index).1 with
        | true => reduceScalar .max fun index => (jets index).2
        | false => (jets index).2)

@[trust_claim] theorem reduce_project_eval {context : Ctx} {shape : Shape} {domain : Domain}
    (row : domain.numericRow = true) (op : Reduction)
    (pure : Pure (Core.Body.reduce (context := context) (shape := shape) row op))
    (jets : Shape.Index shape → (Core.JetAt domain).denote base) (environment : Env base context) :
    projectJet ((Core.Body.reduce row op).eval base pure (jets, environment)) =
      reduceJet op (fun index => projectJet (jets index)) := by
  cases op with
  | sum =>
      simp only [Core.Body.reduce, Phrase.weaken, phrase_walk, Syntax.Binding.Renaming.weaken,
        Core.Body.primals, Core.Body.tangents, phrase_eval, Var.get,
        projectJet, Base.reduce, reduceAt_val (domain := domain) row,
        reduceAt_val (domain := .all) rfl, reduceJet]
  | prod =>
      simp only [Core.Body.reduce, Phrase.weaken, phrase_walk, Syntax.Binding.Renaming.weaken,
        Core.widenValue_eval_val, Core.Body.primals, phrase_eval,
        Var.get, projectJet, Base.reduce, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote,
        reduceAt_val (domain := domain) row, reduceAt_val (domain := .all) rfl, reduceJet]
      congr 2
      apply congrArg (reduceScalar .sum)
      funext index
      unfold relativeTangentJet
      cases base.classify .nonzero (jets index).1.val <;> rfl
  | max | min =>
      simp only [Core.Body.reduce, Phrase.weaken, phrase_walk, Syntax.Binding.Renaming.weaken,
        Core.Body.primals, Core.Body.tangents, phrase_eval, Var.get,
        projectJet, Base.reduce, BinaryOp.eval, reduceAt_val (domain := domain) row,
        reduceAt_val (domain := .all) rfl, reduceJet]
      congr 2
      funext index
      split <;> rename_i compared <;> simp only [compared, reduceAt_val (domain := .all) rfl]

@[trust_claim] theorem reduce_eval {context : Ctx} {shape : Shape} (op : Reduction)
    (pure : Pure (Core.Body.reduce (context := context) (shape := shape) (domain := .all) rfl op))
    (jets : Shape.Index shape → Core.Jet.denote base) (environment : Env base context) :
    (Core.Body.reduce (domain := .all) rfl op).eval base pure (jets, environment) =
      embedJet (reduceJet op (fun index => projectJet (jets index))) := by
  apply projectJet_injective
  rw [projectJet_embed]
  exact reduce_project_eval rfl op pure jets environment

theorem near_all_balls {ι : Type} (fact : ι → selection.Carrier → Prop) :
    (indices : List ι) →
      (∀ index ∈ indices, ∃ radius : selection.Carrier, lt zero radius ∧
        ∀ step : selection.Carrier, lt (abs step) radius → fact index step) →
      ∃ radius : selection.Carrier,
        lt zero radius ∧
          ∀ step : selection.Carrier, lt (abs step) radius → ∀ index ∈ indices, fact index step
  | [], _ => ⟨one, one_positive, fun _ _ _ member => nomatch member⟩
  | index :: rest, near => by
      obtain ⟨headRadius, headPositive, headHolds⟩ := near index List.mem_cons_self
      obtain ⟨restRadius, restPositive, restHolds⟩ :=
        near_all_balls fact rest fun other member => near other (List.mem_cons_of_mem _ member)
      have both : ∀ radius,
          lt zero radius →
            le radius headRadius →
            le radius restRadius →
            ∃ radius : selection.Carrier,
              lt zero radius ∧
                ∀ step : selection.Carrier,
                  lt (abs step) radius →
                    ∀ other ∈ index :: rest, fact other step := fun radius positive belowHead belowRest =>
                      ⟨radius, positive, fun step small other member =>
                        match List.mem_cons.mp member with
                        | .inl here => here ▸ headHolds step (lt_of_lt_of_le small belowHead)
                        | .inr there => restHolds step (lt_of_lt_of_le small belowRest) other there⟩
      rcases le_total headRadius restRadius with smaller | larger
      · exact both headRadius headPositive (le_refl _) smaller
      · exact both restRadius restPositive larger (le_refl _)

theorem near_all {ι : Type} (fact : ι → selection.Carrier → Prop) (indices : List ι)
    (near : ∀ index ∈ indices, NearZeroOn side (fact index)) :
    NearZeroOn side fun step => ∀ index ∈ indices, fact index step :=
  near_all_balls (fun index step => fact index (side.along step)) indices near

namespace Related

variable {shape : Shape} {values : selection.Carrier → Shape.Index shape → selection.Carrier}
variable {jets : Shape.Index shape → selection.Carrier × selection.Carrier}

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.real_fold_sum
    (related : ∀ index, ScalarJetRelated side (fun step => values step index) (jets index)) :
    (indices : List (Shape.Index shape)) →
      ScalarJetRelated side
        (fun step =>
          indices.foldr (fun index total => add (values step index) total) (selection.ofRat 0))
        (indices.foldr (fun index total => add (jets index).1 total) (selection.ofRat 0),
          indices.foldr (fun index total => add (jets index).2 total) (selection.ofRat 0))
  | [] => ⟨rfl, const_slope (selection.ofRat 0)⟩
  | index :: rest => Relation.Related.real_add (related index) (real_fold_sum related rest)

theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.real_fold_prod
    (related : ∀ index, ScalarJetRelated side (fun step => values step index) (jets index))
    (nonzero : ∀ index, (jets index).1 ≠ zero) :
    (indices : List (Shape.Index shape)) →
      ScalarJetRelated side
        (fun step =>
          indices.foldr (fun index total => mul (values step index) total) (selection.ofRat 1))
        (indices.foldr (fun index total => mul (jets index).1 total) (selection.ofRat 1),
          mul (indices.foldr (fun index total => mul (jets index).1 total) (selection.ofRat 1))
            (indices.foldr (fun index total => add (div (jets index).2 (jets index).1) total)
              (selection.ofRat 0)))
  | [] => by
      refine ⟨rfl, ?_⟩
      have slope := const_slope (side := side) (selection.ofRat 1)
      show HasDerivativeOn side _ zero (mul (selection.ofRat 1) (selection.ofRat 0))
      rw [ofRat_zero, mul_zero]
      rw [ofRat_zero] at slope
      exact slope
  | index :: rest => by
      have step := Relation.Related.real_mul (related index) (real_fold_prod related nonzero rest)
      refine ⟨step.1, ?_⟩
      have slope := step.2
      simp only [List.foldr_cons]
      have algebra : ∀ primal tangent product total : selection.Carrier,
          primal ≠ zero →
            add (mul tangent product) (mul primal (mul product total)) =
              mul (mul primal product) (add (div tangent primal) total) := by
        intro primal tangent product total nonzeroPrimal
        rw [mul_add, mul_assoc primal product total, mul_comm primal product,
          mul_assoc product primal, mul_div_cancel tangent nonzeroPrimal, mul_comm product tangent]
      rw [← algebra _ _ _ _ (nonzero index)]
      exact slope

@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.Related.realReduce (op : Reduction)
    (related : ∀ index, ScalarJetRelated side (fun step => values step index) (jets index))
    (admits : Admissibility.ReduceAdmissible op (values zero)) :
    ScalarJetRelated side (fun step => reduceScalar op (values step)) (reduceJet op jets) := by
  have atZero : ∀ index, values zero index = (jets index).1 := fun index => (related index).1
  cases op with
  | sum => exact Relation.Related.real_fold_sum related (Shape.enumerate shape)
  | prod =>
      have nonzero : ∀ index, (jets index).1 ≠ zero := fun index => atZero index ▸ admits index
      have relative : (fun index => relativeTangentJet (jets index)) =
          fun index => div (jets index).2 (jets index).1 := funext fun index =>
        relativeTangentJet_of_nonzero (nonzero index)
      show ScalarJetRelated side _
        (_, mul _ (reduceScalar .sum fun index => relativeTangentJet (jets index)))
      rw [relative]
      exact Relation.Related.real_fold_prod related nonzero (Shape.enumerate shape)
  | max =>
      rcases admits with empty | ⟨best, above⟩
      · simp only [reduceJet, (realReduce_empty empty _).1]
        exact ⟨rfl, const_slope (selection.ofRat 0)⟩
      · have below : ∀ index, le (values zero index) (values zero best) := fun index => by
          by_cases same : index = best
          · rw [same]
            exact le_refl _
          · exact le_of_lt (above index same)
        have primal : reduceScalar .max (fun index => (jets index).1) = (jets best).1 :=
          realReduce_max_eq best fun index => atZero index ▸ atZero best ▸ below index
        have tangent : reduceScalar .max (fun index =>
              match base.lt (jets index).1 (jets best).1 with
              | true => reduceScalar .min fun index => (jets index).2
              | false => (jets index).2) = (jets best).2 := by
          have atBest : base.lt (jets best).1 (jets best).1 = false := realLt_false (lt_irrefl _)
          refine (realReduce_max_eq best fun index => ?_).trans (by rw [atBest])
          rw [atBest]
          by_cases same : index = best
          · rw [same, atBest]
            exact le_refl _
          · have less : base.lt (jets index).1 (jets best).1 = true :=
              realLt_true (atZero index ▸ atZero best ▸ above index same)
            rw [less]
            exact realReduce_min_le (fun index => (jets index).2) best
        have value : reduceJet .max jets = jets best := by simp only [reduceJet, primal, tangent]
        have near :=
          near_all (side := side) (fun index step => le (values step index) (values step best))
            (Shape.enumerate shape) fun index _ => by
              by_cases same : index = best
              · exact NearZeroOn.of_forall fun _ => same ▸ le_refl _
              · exact (positive_near (hasDerivativeOn_sub (related best).2 (related index).2)
                    (sub_positive_iff.mpr (above index same))).mono
                  fun _ stays => le_of_lt (sub_positive_iff.mp stays)
        rw [value]
        exact ScalarJetRelated.congr_near
          (near.mono fun step bound =>
            (realReduce_max_eq best fun index =>
              bound index (Shape.mem_enumerate shape index)).symm)
          (related best)
  | min =>
      rcases admits with empty | ⟨best, below⟩
      · simp only [reduceJet, (realReduce_empty empty _).2]
        exact ⟨rfl, const_slope (selection.ofRat 0)⟩
      · have above : ∀ index, le (values zero best) (values zero index) := fun index => by
          by_cases same : index = best
          · rw [same]
            exact le_refl _
          · exact le_of_lt (below index same)
        have primal : reduceScalar .min (fun index => (jets index).1) = (jets best).1 :=
          realReduce_min_eq best fun index => atZero index ▸ atZero best ▸ above index
        have tangent : reduceScalar .min (fun index =>
              match base.lt (jets best).1 (jets index).1 with
              | true => reduceScalar .max fun index => (jets index).2
              | false => (jets index).2) = (jets best).2 := by
          have atBest : base.lt (jets best).1 (jets best).1 = false := realLt_false (lt_irrefl _)
          refine (realReduce_min_eq best fun index => ?_).trans (by rw [atBest])
          rw [atBest]
          by_cases same : index = best
          · rw [same, atBest]
            exact le_refl _
          · have less : base.lt (jets best).1 (jets index).1 = true :=
              realLt_true (atZero index ▸ atZero best ▸ below index same)
            rw [less]
            exact le_realReduce_max (fun index => (jets index).2) best
        have value : reduceJet .min jets = jets best := by simp only [reduceJet, primal, tangent]
        have near :=
          near_all (side := side) (fun index step => le (values step best) (values step index))
            (Shape.enumerate shape) fun index _ => by
              by_cases same : index = best
              · exact NearZeroOn.of_forall fun _ => same ▸ le_refl _
              · exact (positive_near (hasDerivativeOn_sub (related index).2 (related best).2)
                    (sub_positive_iff.mpr (below index same))).mono
                  fun _ stays => le_of_lt (sub_positive_iff.mp stays)
        rw [value]
        exact ScalarJetRelated.congr_near
          (near.mono fun step bound =>
            (realReduce_min_eq best fun index =>
              bound index (Shape.mem_enumerate shape index)).symm)
          (related best)

end Related

theorem widen_all_eval {context : Ctx} {domain : Domain}
    (pure : Pure (Core.Body.widen (context := context) (Domain.le_all domain)))
    (jet : (Core.JetAt domain).denote base) (environment : Env base context) :
    (Core.Body.widen (Domain.le_all domain)).eval base pure (jet, environment) =
      embedJet (projectJet jet) := by
  simp only [Core.Body.widen, phrase_eval, UnaryOp.eval, Var.get, embedJet, projectJet]
  rfl

theorem clamp_eval {context : Ctx} (pure : Pure (Core.Body.clamp (context := context)))
    (jet : Core.Jet.denote base) (environment : Env base context) :
    projectJet (Core.Body.clamp.eval base pure (jet, environment)) = clampJet (projectJet jet) := by
  have literal : base.rat 0 = selection.ofRat 0 := rfl
  have clamped : base.clamp jet.1.val = (NNReal.ofReal jet.1.val).toReal := rfl
  simp only [Core.Body.clamp, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote, Var.get,
    projectJet, literal, clamped]
  by_cases positive : lt zero jet.1.val
  · simp only [clampJet, ofRat_zero, realLt_true positive, NNReal.toReal_ofReal (le_of_lt positive)]
  · by_cases negative : lt jet.1.val zero
    · simp only [clampJet, ofRat_zero, realLt_false positive, realLt_true negative,
        NNReal.ofReal_of_not_nonnegative (not_le_of_lt negative), NNReal.toReal_zero]
    · have atZero : jet.1.val = zero := Classical.byContradiction fun nonzero =>
        (lt_or_lt_of_ne nonzero).elim negative positive
      simp only [clampJet, ofRat_zero, atZero, realLt_false (lt_irrefl zero),
        NNReal.toReal_ofReal (le_refl zero)]
      cases answered : base.lt zero jet.2.val <;> simp only <;> rfl

theorem positiveSqrt_eval {context : Ctx}
    (pure : Pure (Core.Body.sqrt (context := context) (d := .positive) rfl))
    (jet : (Core.JetAt .positive).denote base) (environment : Env base context) :
    (Core.Body.sqrt (d := .positive) rfl).eval base pure (jet, environment) =
      (UnaryOp.eval base (.sqrt (d := .positive) rfl) jet.1,
        ⟨div jet.2.val
          (add (UnaryOp.eval base (.sqrt (d := .positive) rfl) jet.1).val
            (UnaryOp.eval base (.sqrt (d := .positive) rfl) jet.1).val), True.intro⟩) := by
  have classified := Carrier.Uniform.toPositive_of_positive jet.1.property
  simp only [Core.Body.sqrt, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, classified]
  rfl

theorem nnrealSqrt_refined_eval {context : Ctx}
    (pure : Pure (Core.Body.sqrt (context := context) (d := .nonneg) rfl))
    (jet : Core.NNJet.denote base) (environment : Env base context) :
    projectJet ((Core.Body.sqrt (d := .nonneg) rfl).eval base pure (jet, environment)) =
      nnrealSqrtJet (projectJet jet) := by
  have clamped : (⟨base.clamp jet.1.val, base.clamp_mem jet.1.val⟩ : base.Refined .nonneg) =
      jet.1 := NNReal.ofReal_toReal jet.1
  simp only [Core.Body.sqrt, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote, Var.get]
  unfold nnrealSqrtJet
  simp only [projectJet, clamped]
  cases base.classify .positive jet.1.val <;> rfl

theorem add_eval {context : Ctx} {d e r : Domain} (row : d.addRow e = some r)
    (pure : Pure (Core.Body.add (context := context) row)) (left : (Core.JetAt d).denote base)
    (right : (Core.JetAt e).denote base) (environment : Env base context) :
    projectJet ((Core.Body.add row).eval base pure ((left, right), environment)) =
      (add left.1.val right.1.val, add left.2.val right.2.val) := by
  simp only [Core.Body.add, phrase_eval, Var.get, BinaryOp.eval, projectJet] <;> rfl

theorem mul_eval {context : Ctx} {d e r : Domain} (row : d.mulRow e = some r)
    (pure : Pure (Core.Body.mul (context := context) row)) (left : (Core.JetAt d).denote base)
    (right : (Core.JetAt e).denote base) (environment : Env base context) :
    projectJet ((Core.Body.mul row).eval base pure ((left, right), environment)) =
      (mul left.1.val right.1.val,
        add (mul left.2.val right.1.val) (mul left.1.val right.2.val)) := by
  simp only [Core.Body.mul, phrase_eval, Var.get, BinaryOp.eval, Core.widenValue_eval_val,
    projectJet]
  rfl

theorem div_eval {context : Ctx} {d e r : Domain} (row : d.divRow e = some r)
    (pure : Pure (Core.Body.div (context := context) row)) (left : (Core.JetAt d).denote base)
    (right : (Core.JetAt e).denote base) (environment : Env base context) :
    projectJet ((Core.Body.div row).eval base pure ((left, right), environment)) =
      (div left.1.val right.1.val,
        div (sub left.2.val (mul (div left.1.val right.1.val) right.2.val)) right.1.val) := by
  simp only [Core.Body.div, Core.widenValue_eval_val, phrase_eval, BinaryOp.eval, Var.get,
    projectJet]
  rfl

theorem divClassified_eval {context : Ctx}
    (pure : Pure (Core.Body.divClassified (context := context))) (left right : Core.Jet.denote base)
    (environment : Env base context) :
    Core.Body.divClassified.eval base pure ((left, right), environment) =
      embedJet (divClassifiedJet (projectJet left) (projectJet right)) := by
  apply projectJet_injective
  by_cases nonzero : right.1.val ≠ zero
  · have classified : base.classify .nonzero right.1.val = .inr ⟨right.1.val, nonzero⟩ :=
      classify_of_holds (holds := (· ≠ zero)) nonzero
    simp only [Core.Body.divClassified, Core.binary, phrase_eval, Var.get, UnaryOp.eval,
      divClassifiedJet, projectJet, classified]
    have bodyPure : Pure (Core.Body.div
      (context := .real .nonzero :: .product Core.Jet Core.Jet :: context) (d := .all)
      (e := .nonzero) rfl) := rfl
    change projectJet ((Core.Body.div (d := .all) (e := .nonzero) rfl).eval base bodyPure
      ((left, (⟨right.1.val, nonzero⟩, right.2)),
        (⟨right.1.val, nonzero⟩, (left, right), environment))) =
      (div left.1.val right.1.val,
        div (div (sub (mul left.2.val right.1.val) (mul left.1.val right.2.val)) right.1.val) right.1.val)
    have quotient : div (sub (mul left.2.val right.1.val) (mul left.1.val right.2.val))
          right.1.val = sub left.2.val (mul (div left.1.val right.1.val) right.2.val) := by
      rw [sub_div, div_mul_right, div_mul_cancel _ nonzero, div_mul_right]
    rw [div_eval, quotient]
  · have classified : base.classify .nonzero right.1.val = .inl () :=
      classify_of_not_holds (holds := (· ≠ zero)) nonzero
    simp only [Core.Body.divClassified, Core.binary, phrase_eval, Var.get, UnaryOp.eval,
      divClassifiedJet, projectJet, classified]
    rfl

theorem log1pAboveMinusOne_eval {context : Ctx}
    (pure : Pure (Core.Body.log1pAboveMinusOne (context := context))) (jet : Core.AJet.denote base)
    (environment : Env base context) :
    Core.Body.log1pAboveMinusOne.eval base pure (jet, environment) =
      embedJet (base.log1p jet.1, div jet.2.val (add (selection.ofRat 1) jet.1.val)) := by
  have guard : base.classify .positive (add (selection.ofRat 1) jet.1.val) =
      .inr ⟨_, Relation.Related.one_add_positive jet.1.property⟩ :=
    Carrier.Uniform.toPositive_of_positive (Relation.Related.one_add_positive jet.1.property)
  simp only [Core.Body.log1pAboveMinusOne, phrase_eval, UnaryOp.eval, BinaryOp.eval,
    LiteralForm.denote, Var.get]
  split
  · rename_i classified
    exact absurd (classified.symm.trans guard) Sum.inl_ne_inr
  · rename_i classified
    cases classified.symm.trans guard
    rfl

theorem atan_eval {context : Ctx} (pure : Pure (Core.Body.atan (context := context)))
    (jet : Core.Jet.denote base) (environment : Env base context) :
    Core.Body.atan.eval base pure (jet, environment) =
      embedJet (base.atan jet.1.val,
        div jet.2.val (add (selection.ofRat 1) (mul jet.1.val jet.1.val))) := by
  apply projectJet_injective
  have square : (NNReal.ofReal (mul jet.1.val jet.1.val)).toReal = mul jet.1.val jet.1.val :=
    NNReal.toReal_ofReal (mul_self_nonnegative jet.1.val)
  simp only [Core.Body.atan, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote, Var.get,
    projectJet, embedJet]
  change (base.atan jet.1.val,
    div jet.2.val (add (selection.ofRat 1) (NNReal.ofReal (mul jet.1.val jet.1.val)).toReal)) = _
  rw [square]

theorem logNormalCdf_eval {context : Ctx}
    (pure : Pure (Core.Body.logNormalCdf (context := context))) (jet : Core.Jet.denote base)
    (environment : Env base context) :
    Core.Body.logNormalCdf.eval base pure (jet, environment) =
      embedJet (base.logNormalCdf jet.1.val, mul (logNormalCdfSlope jet.1.val) jet.2.val) := by
  simp only [Core.Body.logNormalCdf, phrase_eval, UnaryOp.eval, BinaryOp.eval, NullaryOp.eval,
    LiteralForm.denote, Var.get]
  unfold logNormalCdfSlope
  rfl

theorem unary_child_pure {context : Ctx} {argument result : Ty} {op : UnaryOp argument result}
    {child : context ⊢ argument} (pure : Pure (Phrase.unary op child)) : Pure child := by
  simpa only [RePPL.Ch.Syntax.Core.Pure, Phrase.admitted] using pure

theorem dualValue_listFold {context : Ctx} {element result : Ty}
    (step : context ⊢ element → result → result) (initial : context ⊢ result)
    (values : context ⊢ List element) :
    Core.dualValue (Phrase.listFold step initial values) =
      Phrase.listFold (Core.dualValue step) (Core.dualValue initial) (Core.dualValue values) := by
  simp only [Phrase.listFold, Surface.Derived.List.foldValue, Surface.Derived.List.foldBody,
    Core.dualValue, Core.dualPhrase, Core.dualValue_weaken]
  rfl

theorem Relation.Related.intervalSum_of_locallyConstant
    {curve : selection.Carrier → Unit ⊕ base.Refined .unitInterval}
    {value : Unit ⊕ base.Refined .unitInterval} (constant : LocallyConstant side curve)
    (same : curve zero = value) : Related side (.sum .unit (.real .unitInterval)) curve value := by
  cases value with
  | inl value =>
      exact ⟨fun _ => value, constant.mono (fun _ equal => equal.trans same),
        Relation.LocallyConstant.const value, rfl⟩
  | inr value =>
      exact ⟨fun _ => value, constant.mono (fun _ equal => equal.trans same),
        Relation.LocallyConstant.const value, rfl⟩

namespace Case

variable {context : Ctx} {curve : selection.Carrier → Env base context}
variable {dual : Env base (Core.dualCtx context)}

theorem atomEq (left right : context ⊢ String) (pure : Pure (Phrase.atomEq left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.atomEq left right) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact ⟨Relation.LocallyConstant.combine (fun first second => (String.decEq first second).decide)
      leftRelated.1 rightRelated.1,
    congr (congrArg (fun first second => (String.decEq first second).decide) leftRelated.2)
      rightRelated.2⟩

theorem indexEq {shape : Shape} (left right : context ⊢ Ty.index shape)
    (pure : Pure (Phrase.indexEq left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.indexEq left right) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact ⟨Relation.LocallyConstant.combine (fun first second => Shape.indexEqual shape first second)
      leftRelated.1 rightRelated.1,
    congr (congrArg (fun first second => Shape.indexEqual shape first second) leftRelated.2)
      rightRelated.2⟩

@[trust_claim] theorem indexArith {n m : Nat} (op : IndexArith) (left : context ⊢ Ty.index [n])
    (right : context ⊢ Ty.index [m]) (pure : Pure (Phrase.indexArith op left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.indexArith op left right) pure curve dual := by
  let resultCurve := fun step =>
    op.eval (left.eval base (Pure.left pure) (curve step))
      (right.eval base (Pure.right pure) (curve step))
  let resultDual := op.eval
    ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual)
    ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure)) dual)
  have constant : Relation.LocallyConstant side resultCurve :=
    Relation.LocallyConstant.combine (IndexArith.eval op) leftRelated.1 rightRelated.1
  have atZero : resultCurve zero = resultDual :=
    congr (congrArg (IndexArith.eval op) leftRelated.2) rightRelated.2
  have self : Relation.Related side (Checked n) (fun _ => resultDual) resultDual := by
    cases resultDual with
    | inl outside =>
        cases outside with
        | inl index =>
            exact ⟨fun _ => Sum.inl index, NearZeroOn.of_forall (fun _ => rfl), fun _ => index,
              NearZeroOn.of_forall (fun _ => rfl), Relation.LocallyConstant.const index, rfl⟩
        | inr index =>
            exact ⟨fun _ => Sum.inr index, NearZeroOn.of_forall (fun _ => rfl), fun _ => index,
              NearZeroOn.of_forall (fun _ => rfl), Relation.LocallyConstant.const index, rfl⟩
    | inr index =>
        exact ⟨fun _ => index, NearZeroOn.of_forall (fun _ => rfl),
          Relation.LocallyConstant.const index, rfl⟩
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact Relation.Related.congr_near (Checked n)
    (constant.mono fun _ equal => atZero.symm.trans equal.symm) self

theorem app {argument result : Ty} (function : context ⊢ argument → result)
    (input : context ⊢ argument) (pure : Pure (Phrase.app function input))
    (functionRelated : Relation.ValueRelated side function (Pure.left pure) curve dual)
    (inputRelated : Relation.ValueRelated side input (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.app function input) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact functionRelated _ _ inputRelated

theorem intervalLt (left right : context ⊢ 𝕀) (pure : Pure (Phrase.lt .unitInterval left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.lt .unitInterval left right) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact ⟨Relation.LocallyConstant.combine
      (fun (x y : base.Refined .unitInterval) => base.lt x.val y.val) leftRelated.1 rightRelated.1,
    congr (congrArg (fun (x y : base.Refined .unitInterval) => base.lt x.val y.val) leftRelated.2)
      rightRelated.2⟩

theorem add {d e r : Domain} (row : d.addRow e = some r) (left : context ⊢ (.real d))
    (right : context ⊢ (.real e)) (pure : Pure (Phrase.add row left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.add row left right) pure curve dual := by
  cases d <;>
    cases e <;>
    cases r <;>
    cases row <;>
    · simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval]
      apply Relation.RelatedReal.some_iff_scalar.mpr
      rw [add_eval]
      exact Relation.Related.real_add (Relation.RelatedReal.some_iff_scalar.mp leftRelated)
        (Relation.RelatedReal.some_iff_scalar.mp rightRelated)

theorem mul {d e r : Domain} (row : d.mulRow e = some r) (left : context ⊢ (.real d))
    (right : context ⊢ (.real e)) (pure : Pure (Phrase.mul row left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.mul row left right) pure curve dual := by
  cases d <;>
    cases e <;>
    cases r <;>
    cases row <;>
    · simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval]
      apply Relation.RelatedReal.some_iff_scalar.mpr
      rw [mul_eval]
      exact Relation.Related.real_mul (Relation.RelatedReal.some_iff_scalar.mp leftRelated)
        (Relation.RelatedReal.some_iff_scalar.mp rightRelated)

theorem realSub (left right : context ⊢ ℝ) (pure : Pure (Phrase.sub left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.sub left right) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.Body.sub,
    phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr (Relation.Related.real_sub
    (Relation.RelatedReal.all_iff_scalar.mp leftRelated)
    (Relation.RelatedReal.all_iff_scalar.mp rightRelated))

theorem realLt (left right : context ⊢ ℝ) (pure : Pure (Phrase.lt .all left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual)
    (site : (left.eval base (Pure.left pure) (curve zero)).val ≠
        (right.eval base (Pure.right pure) (curve zero)).val ∨
      Relation.LocallyConstant side fun step =>
        base.lt (left.eval base (Pure.left pure) (curve step)).val
          (right.eval base (Pure.right pure) (curve step)).val) :
    Relation.ValueRelated side (Phrase.lt .all left right) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  have leftRaw := Relation.RelatedReal.all_iff_scalar.mp leftRelated
  have rightRaw := Relation.RelatedReal.all_iff_scalar.mp rightRelated
  exact site.elim (Relation.Related.realLt leftRaw rightRaw) fun constant =>
    ⟨constant,
      congr (congrArg (BinaryOp.eval base (.lt .all)) (Subtype.ext leftRelated.1))
        (Subtype.ext rightRelated.1)⟩

theorem div {d e r : Domain} (row : d.divRow e = some r) (left : context ⊢ (.real d))
    (right : context ⊢ (.real e)) (pure : Pure (Phrase.div row left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.div row left right) pure curve dual := by
  have divisor := Domain.divRow_le row
  cases d <;>
    cases e <;>
    cases r <;>
    cases row <;>
    · simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval]
      apply Relation.RelatedReal.some_iff_scalar.mpr
      rw [div_eval]
      exact Relation.Related.real_div (Relation.RelatedReal.some_iff_scalar.mp leftRelated)
        (Relation.RelatedReal.some_iff_scalar.mp rightRelated)
        (Relation.Related.refined_ne_zero divisor _)

@[trust_claim] theorem positiveSqrt (child : context ⊢ ℝ>0)
    (pure : Pure (Phrase.sqrt (d := .positive) rfl child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.sqrt (d := .positive) rfl child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, phrase_eval, positiveSqrt_eval]
  exact Relation.RelatedReal.positive_iff_scalar.mpr
    (Relation.Related.positiveSqrt (Relation.RelatedReal.positive_iff_scalar.mp childRelated))

@[trust_claim] theorem expPositive (child : context ⊢ ℝ) (pure : Pure (Phrase.exp child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.exp child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.expPositive, phrase_eval, Var.get]
  exact Relation.RelatedReal.positive_iff_scalar.mpr
    (Relation.Related.expPositive (Relation.RelatedReal.all_iff_scalar.mp childRelated))

@[trust_claim] theorem logPositive (child : context ⊢ ℝ>0) (pure : Pure (Phrase.log child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.log child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.logPositive (Relation.RelatedReal.positive_iff_scalar.mp childRelated))

@[trust_claim] theorem sin (child : context ⊢ ℝ) (pure : Pure (Phrase.sin child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.sin child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.sin, phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.sin (Relation.RelatedReal.all_iff_scalar.mp childRelated))

@[trust_claim] theorem cos (child : context ⊢ ℝ) (pure : Pure (Phrase.cos child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.cos child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.cos, phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.cos (Relation.RelatedReal.all_iff_scalar.mp childRelated))

@[trust_claim] theorem atan (child : context ⊢ ℝ) (pure : Pure (Phrase.atan child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.atan child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval,
    atan_eval]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.atan (Relation.RelatedReal.all_iff_scalar.mp childRelated))

@[trust_claim] theorem logNormalCdf (child : context ⊢ ℝ) (pure : Pure (Phrase.logNormalCdf child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.logNormalCdf child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval,
    logNormalCdf_eval]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.logNormalCdf (Relation.RelatedReal.all_iff_scalar.mp childRelated))

@[trust_claim] theorem tanh (child : context ⊢ ℝ) (pure : Pure (Phrase.tanh child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.tanh child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.tanh, phrase_eval, Var.get, LiteralForm.denote]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.tanh (Relation.RelatedReal.all_iff_scalar.mp childRelated))

theorem intervalToReal (child : context ⊢ 𝕀)
    (pure : Pure (Phrase.widen (d := .unitInterval) (e := .all)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .unitInterval) (e := .all)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact Relation.RelatedReal.all_iff_scalar.mpr (Relation.Related.interval_to_real childRelated)

@[trust_claim] theorem intervalToNNReal (child : context ⊢ 𝕀)
    (pure : Pure (Phrase.widen (d := .unitInterval) (e := .nonneg)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .unitInterval) (e := .nonneg)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact Relation.RelatedReal.nonneg_iff_scalar.mpr
    (Relation.Related.interval_to_nnreal childRelated)

theorem nnrealToReal (child : context ⊢ ℝ≥0)
    (pure : Pure (Phrase.widen (d := .nonneg) (e := .all)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .nonneg) (e := .all)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual, Core.unary,
    Core.Body.widen, Ty.share, phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.nnreal_to_real (Relation.RelatedReal.nonneg_iff_scalar.mp childRelated))

@[trust_claim] theorem positiveToReal (child : context ⊢ ℝ>0)
    (pure : Pure (Phrase.widen (d := .positive) (e := .all)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .positive) (e := .all)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.widen, phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr (Relation.Related.positiveToReal_eval
    (Relation.RelatedReal.positive_iff_scalar.mp childRelated))

@[trust_claim] theorem positiveToNNReal (child : context ⊢ ℝ>0)
    (pure : Pure (Phrase.widen (d := .positive) (e := .nonneg)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .positive) (e := .nonneg)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.widen, phrase_eval, Var.get]
  exact Relation.RelatedReal.nonneg_iff_scalar.mpr (Relation.Related.positiveToNNReal_eval
    (Relation.RelatedReal.positive_iff_scalar.mp childRelated))

theorem positiveToNonzero (child : context ⊢ ℝ>0)
    (pure : Pure (Phrase.widen (d := .positive) (e := .nonzero)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .positive) (e := .nonzero)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.widen, phrase_eval, Var.get]
  exact Relation.RelatedReal.nonzero_iff_scalar.mpr (Relation.Related.positiveToNonzero_eval
    (Relation.RelatedReal.positive_iff_scalar.mp childRelated))

theorem nonzeroToReal (child : context ⊢ (.real .nonzero))
    (pure : Pure (Phrase.widen (d := .nonzero) (e := .all)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .nonzero) (e := .all)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.widen, phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.nonzeroToReal_eval (Relation.RelatedReal.nonzero_iff_scalar.mp childRelated))

theorem aboveMinusOneToReal (child : context ⊢ (.real .aboveMinusOne))
    (pure : Pure (Phrase.widen (d := .aboveMinusOne) (e := .all)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .aboveMinusOne) (e := .all)
        (by decide) child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.widen, phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr (Relation.Related.aboveMinusOneToReal_eval
    (Relation.RelatedReal.aboveMinusOne_iff_scalar.mp childRelated))

theorem log1pAboveMinusOne (child : context ⊢ (.real .aboveMinusOne))
    (pure : Pure (Phrase.log1p child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.log1p child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval,
    log1pAboveMinusOne_eval]
  exact Relation.RelatedReal.all_iff_scalar.mpr (Relation.Related.log1pAboveMinusOne
    (Relation.RelatedReal.aboveMinusOne_iff_scalar.mp childRelated))

theorem realNeg (child : context ⊢ ℝ) (pure : Pure (Phrase.neg child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.neg child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.Body.neg,
    phrase_eval, Var.get]
  exact Relation.RelatedReal.all_iff_scalar.mpr
    (Relation.Related.real_neg (Relation.RelatedReal.all_iff_scalar.mp childRelated))

theorem toNNReal (child : context ⊢ ℝ) (pure : Pure (Phrase.clamp child))
    (childRelated : Relation.ValueRelated side child pure curve dual)
    (site : Admissibility.KinkFree side
      ((child.eval base pure (curve zero)).val ≠ zero ∨ Relation.LocallyConstant side fun step =>
        (child.eval base pure (curve step)).val)) :
    Relation.ValueRelated side (Phrase.clamp child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval]
  apply Relation.RelatedReal.nonneg_iff_scalar.mpr
  have bodyPure : Pure (Core.Body.clamp (context := Core.dualCtx context)) := rfl
  change NonnegativeJetRelated side _
    (projectJet (Core.Body.clamp.eval base bodyPure
      (((Core.dualValue child).eval base (Core.dualValue_pure pure) dual), dual)))
  rw [clamp_eval]
  have childRaw := Relation.RelatedReal.all_iff_scalar.mp childRelated
  by_cases vanishes : (child.eval base pure (curve zero)).val = zero
  · cases side with
    | two =>
        exact Relation.Related.to_nnreal_vanishing childRaw
          (site.resolve_left fun nonzero => nonzero vanishes) vanishes
    | right => exact Relation.Related.to_nnreal_tie childRaw vanishes
  · exact Relation.Related.to_nnreal childRaw vanishes

@[trust_claim] theorem toPositive (child : context ⊢ ℝ)
    (pure : Pure (Phrase.classify .positive child))
    (childRelated : Relation.ValueRelated side child pure curve dual)
    (site : (child.eval base pure (curve zero)).val ≠ zero ∨
      Relation.LocallyConstant side fun step => (child.eval base pure (curve step)).val) :
    Relation.ValueRelated side (Phrase.classify .positive child) pure curve dual := by
  have related :=
    Relation.Related.toPositive (Relation.RelatedReal.all_iff_scalar.mp childRelated) site
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.toPositive, phrase_eval, Var.get]
  split <;>
    rename_i answered <;>
    simp only [guardJet, Core.dualValue, answered] at related <;>
    exact related

theorem classifyNonzero (child : context ⊢ ℝ) (pure : Pure (Phrase.classify .nonzero child))
    (childRelated : Relation.ValueRelated side child pure curve dual)
    (site : (child.eval base pure (curve zero)).val ≠ zero ∨
      Relation.LocallyConstant side fun step => (child.eval base pure (curve step)).val) :
    Relation.ValueRelated side (Phrase.classify .nonzero child) pure curve dual := by
  have related :=
    Relation.Related.classifyNonzero (Relation.RelatedReal.all_iff_scalar.mp childRelated) site
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.classifyNonzero, phrase_eval, Var.get]
  split <;>
    rename_i answered <;>
    simp only [classifyNonzeroJet, Core.dualValue, answered] at related <;>
    exact related

theorem classifyAboveMinusOne (child : context ⊢ ℝ)
    (pure : Pure (Phrase.classify .aboveMinusOne child))
    (childRelated : Relation.ValueRelated side child pure curve dual)
    (site : (child.eval base pure (curve zero)).val ≠ (selection.ofRat (-1)) ∨
      Relation.LocallyConstant side fun step => (child.eval base pure (curve step)).val) :
    Relation.ValueRelated side (Phrase.classify .aboveMinusOne child) pure curve dual := by
  have related := Relation.Related.classifyAboveMinusOne
    (Relation.RelatedReal.all_iff_scalar.mp childRelated) site
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.classifyAboveMinusOne, phrase_eval, Var.get]
  split <;>
    rename_i answered <;>
    simp only [classifyAboveMinusOneJet, Core.dualValue, answered] at related <;>
    exact related

theorem classifyNNReal (child : context ⊢ ℝ) (pure : Pure (Phrase.classify .nonneg child))
    (childRelated : Relation.ValueRelated side child pure curve dual)
    (site : (child.eval base pure (curve zero)).val ≠ zero ∨
      Relation.LocallyConstant side fun step => (child.eval base pure (curve step)).val) :
    Relation.ValueRelated side (Phrase.classify .nonneg child) pure curve dual := by
  have related :=
    Relation.Related.classifyNNReal (Relation.RelatedReal.all_iff_scalar.mp childRelated) site
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, Core.UnaryOp.dual,
    Core.unary, Core.Body.classifyNNReal, phrase_eval, Var.get]
  split <;>
    rename_i answered <;>
    simp only [classifyNNRealJet, Core.dualValue, answered] at related <;>
    exact related

theorem nnrealSqrt (child : context ⊢ ℝ≥0) (pure : Pure (Phrase.sqrt (d := .nonneg) rfl child))
    (childRelated : Relation.ValueRelated side child pure curve dual)
    (site : lt zero (NNReal.toReal (child.eval base pure (curve zero))) ∨
      Relation.LocallyConstant side fun step => child.eval base pure (curve step)) :
    Relation.ValueRelated side (Phrase.sqrt (d := .nonneg) rfl child) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Ty.share, phrase_eval]
  apply Relation.RelatedReal.nonneg_iff_scalar.mpr
  have bodyPure : Pure (Core.Body.sqrt (context := Core.dualCtx context) (d := .nonneg) rfl) := rfl
  change NonnegativeJetRelated side _
    (projectJet ((Core.Body.sqrt (d := .nonneg) rfl).eval base bodyPure
      (((Core.dualValue child).eval base (Core.dualValue_pure pure) dual), dual)))
  rw [nnrealSqrt_refined_eval]
  exact Relation.Related.nnrealSqrt (Relation.RelatedReal.nonneg_iff_scalar.mp childRelated) site

theorem tensorIndex {shape : Shape} {element : Ty} (tensor : context ⊢ element^shape)
    (index : context ⊢ Fin shape) (pure : Pure (Phrase.tensorIndex tensor index))
    (tensorRelated : Relation.ValueRelated side tensor (Pure.left pure) curve dual)
    (indexRelated : Relation.ValueRelated side index (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.tensorIndex tensor index) pure curve dual := by
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
  exact Relation.Related.tensor_index tensorRelated indexRelated

theorem listFold {element result : Ty} (step : context ⊢ element → result → result)
    (initial : context ⊢ result) (values : context ⊢ List element)
    (pure : Pure (Phrase.listFold step initial values))
    (stepRelated : Relation.ValueRelated side step
      ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).1 curve dual)
    (initialRelated : Relation.ValueRelated side initial
      ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).2.1 curve dual)
    (valuesRelated : Relation.ValueRelated side values
      ((Surface.Derived.List.foldValue_pure_iff step initial values).mp pure).2.2 curve dual) :
    Relation.ValueRelated side (Phrase.listFold step initial values) pure curve dual := by
  have pures := (Surface.Derived.List.foldValue_pure_iff step initial values).mp pure
  have dualPure := Surface.Derived.List.foldValue_pure (Core.dualValue_pure pures.1)
    (Core.dualValue_pure pures.2.1) (Core.dualValue_pure pures.2.2)
  have dualEval := Core.value_eval_of_eq base (dualValue_listFold step initial values)
    (pure := Core.dualValue_pure pure) (otherPure := dualPure) dual
  simp only [Relation.ValueRelated]
  rw [dualEval]
  simp only [Surface.Derived.ListLaw.eval_foldValue base (step := step) (initial := initial) (values := values)
      pures.1 pures.2.1 pures.2.2,
    Surface.Derived.ListLaw.eval_foldValue base (step := Core.dualValue step) (initial := Core.dualValue initial)
      (values := Core.dualValue values) (Core.dualValue_pure pures.1)
      (Core.dualValue_pure pures.2.1) (Core.dualValue_pure pures.2.2)]
  exact Relation.Related.foldr stepRelated initialRelated valuesRelated

theorem ite {result : Ty} (condition : context ⊢ 𝔹) (left right : context ⊢ result)
    (pure : Pure (Phrase.ite condition left right))
    (conditionRelated : Relation.Related side (ty% 𝔹)
      (fun step => condition.eval base (Pure.left pure) (curve step))
      ((Core.dualValue condition).eval base (Core.dualValue_pure (Pure.left pure)) dual))
    (trueRelated : condition.eval base (Pure.left pure) (curve zero) = true →
      Relation.Related side result
        (fun step => left.eval base (Pure.left (Pure.right pure)) (curve step))
        ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left (Pure.right pure))) dual))
    (falseRelated : condition.eval base (Pure.left pure) (curve zero) = false →
      Relation.Related side result
        (fun step => right.eval base (Pure.right (Pure.right pure)) (curve step))
        ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right (Pure.right pure)))
          dual)) :
    Relation.Related side result
      (fun step => (Phrase.ite condition left right).eval base pure (curve step))
      ((Core.dualValue (Phrase.ite condition left right)).eval base (Core.dualValue_pure pure)
        dual) := by
  obtain ⟨⟨radius, positive, constant⟩, atZero⟩ := conditionRelated
  simp only [Core.dualValue] at atZero trueRelated falseRelated
  simp only [Core.dualValue, Core.dualPhrase, phrase_eval]
  rw [← atZero]
  cases value : condition.eval base (Pure.left pure) (curve zero) with
  | true =>
      refine Relation.Related.congr_near result ⟨radius, positive, fun step small => ?_⟩
        (trueRelated value)
      have atStep : condition.eval base (Pure.left pure) (curve (side.along step)) = true :=
        (constant step small).trans value
      simp only [atStep]
  | false =>
      refine Relation.Related.congr_near result ⟨radius, positive, fun step small => ?_⟩
        (falseRelated value)
      have atStep : condition.eval base (Pure.left pure) (curve (side.along step)) = false :=
        (constant step small).trans value
      simp only [atStep]

theorem valueSumCases {left right result : Ty} (scrutinee : context ⊢ left ⊕ right)
    (onLeft : (context, left) ⊢ result) (onRight : (context, right) ⊢ result)
    (pure : Pure (Phrase.valueSumCases scrutinee onLeft onRight))
    (scrutineeRelated : Relation.Related side (ty% left ⊕ right)
      (fun step => scrutinee.eval base (Pure.left pure) (curve step))
      ((Core.dualValue scrutinee).eval base (Core.dualValue_pure (Pure.left pure)) dual))
    (leftRelated : ∀ (branch : selection.Carrier → left.denote base)
      (value : (Core.dualTy left).denote base),
      Relation.Related side left branch value →
        NearZeroOn side
          (fun step => scrutinee.eval base (Pure.left pure) (curve step) = Sum.inl (branch step)) →
        Relation.Related side result
          (fun step => onLeft.eval base (Pure.left (Pure.right pure)) (branch step, curve step))
          ((Core.dualValue onLeft).eval base (Core.dualValue_pure (Pure.left (Pure.right pure)))
            (value, dual)))
    (rightRelated : ∀ (branch : selection.Carrier → right.denote base)
      (value : (Core.dualTy right).denote base),
      Relation.Related side right branch value →
        NearZeroOn side
          (fun step => scrutinee.eval base (Pure.left pure) (curve step) = Sum.inr (branch step)) →
        Relation.Related side result
          (fun step => onRight.eval base (Pure.right (Pure.right pure)) (branch step, curve step))
          ((Core.dualValue onRight).eval base (Core.dualValue_pure (Pure.right (Pure.right pure)))
            (value, dual))) :
    Relation.Related side result
      (fun step => (Phrase.valueSumCases scrutinee onLeft onRight).eval base pure (curve step))
      ((Core.dualValue (Phrase.valueSumCases scrutinee onLeft onRight)).eval base
        (Core.dualValue_pure pure) dual) := by
  simp only [Core.dualValue] at scrutineeRelated leftRelated rightRelated
  simp only [Core.dualValue, Core.dualPhrase, phrase_eval]
  revert scrutineeRelated
  cases (Core.dualPhrase scrutinee).eval base (Core.dualValue_pure (Pure.left pure)) dual with
  | inl value =>
      rintro ⟨branch, near, branchRelated⟩
      have taken := leftRelated branch value branchRelated near
      obtain ⟨radius, positive, equal⟩ := near
      refine Relation.Related.congr_near result ⟨radius, positive, fun step small => ?_⟩ taken
      have atStep : scrutinee.eval base (Pure.left pure) (curve (side.along step)) =
          Sum.inl (branch (side.along step)) := equal step small
      simp only [atStep]
  | inr value =>
      rintro ⟨branch, near, branchRelated⟩
      have taken := rightRelated branch value branchRelated near
      obtain ⟨radius, positive, equal⟩ := near
      refine Relation.Related.congr_near result ⟨radius, positive, fun step small => ?_⟩ taken
      have atStep : scrutinee.eval base (Pure.left pure) (curve (side.along step)) =
          Sum.inr (branch (side.along step)) := equal step small
      simp only [atStep]

theorem listView {element : Ty} (child : context ⊢ List element) (pure : Pure child)
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.listView child) (Surface.Derived.List.viewValue_pure pure)
      curve dual :=
  Relation.Case.unroll child ⟨rfl⟩ (Surface.Derived.List.viewValue_pure pure) childRelated

theorem reduce_real {shape : Shape} (op : Reduction) (tensor : context ⊢ ℝ^shape)
    (pure : Pure (Phrase.reduce op (.real .all rfl) tensor))
    (tensorRelated : Relation.Related side (ty% ℝ^shape)
      (fun step => tensor.eval base pure (curve step))
      ((Core.dualValue tensor).eval base (Core.dualValue_pure pure) dual))
    (admits : Admissibility.ReduceAdmissible op fun index =>
      (tensor.eval base pure (curve zero) index).val) :
    Relation.Related side (ty% ℝ)
      (fun step => (Phrase.reduce op (.real .all rfl) tensor).eval base pure (curve step))
      ((Core.dualValue (Phrase.reduce op (.real .all rfl) tensor)).eval base
        (Core.dualValue_pure pure) dual) := by
  have jet : (Core.dualValue (Phrase.reduce op (.real .all rfl) tensor)).eval base
        (Core.dualValue_pure pure) dual =
      embedJet (reduceJet op (fun index =>
        projectJet ((Core.dualValue tensor).eval base (Core.dualValue_pure pure) dual index))) := by
    simp only [Core.dualValue, Core.dualPhrase, Core.Numeric.dualReduce, Core.unary, Ty.share,
      phrase_eval]
    exact reduce_eval op _ _ dual
  rw [jet]
  apply Relation.RelatedReal.all_iff_scalar.mpr
  simp only [phrase_eval, Base.reduce, reduceAt_val (domain := .all) rfl, embedJet]
  exact Relation.Related.realReduce op
    (fun index => Relation.RelatedReal.all_iff_scalar.mp (tensorRelated index)) admits

theorem reduce_nnreal {shape : Shape} (op : Reduction) (tensor : context ⊢ ℝ≥0^shape)
    (pure : Pure (Phrase.reduce op (.real .nonneg rfl) tensor))
    (tensorRelated : Relation.Related side (ty% ℝ≥0^shape)
      (fun step => tensor.eval base pure (curve step))
      ((Core.dualValue tensor).eval base (Core.dualValue_pure pure) dual))
    (admits : Admissibility.ReduceAdmissible op fun index =>
      (tensor.eval base pure (curve zero) index).val) :
    Relation.Related side (ty% ℝ≥0)
      (fun step => (Phrase.reduce op (.real .nonneg rfl) tensor).eval base pure (curve step))
      ((Core.dualValue (Phrase.reduce op (.real .nonneg rfl) tensor)).eval base
        (Core.dualValue_pure pure) dual) := by
  have jet : projectJet ((Core.dualValue (Phrase.reduce op (.real .nonneg rfl) tensor)).eval base
        (Core.dualValue_pure pure) dual) =
      reduceJet op (fun index =>
        projectJet ((Core.dualValue tensor).eval base (Core.dualValue_pure pure) dual index)) := by
    simp only [Core.dualValue, Core.dualPhrase, Core.Numeric.dualReduce, Core.dualCast, Core.unary,
      Ty.share, phrase_eval]
    exact reduce_project_eval rfl op _ _ dual
  apply Relation.RelatedReal.nonneg_iff_scalar.mpr
  change NonnegativeJetRelated side _
    (projectJet ((Core.dualValue (Phrase.reduce op (.real .nonneg rfl) tensor)).eval base
      (Core.dualValue_pure pure) dual))
  rw [jet]
  simp only [NonnegativeJetRelated, phrase_eval, Base.reduce, reduceAt_val (domain := .nonneg) rfl]
  exact Relation.Related.realReduce op
    (fun index => Relation.RelatedReal.nonneg_iff_scalar.mp (tensorRelated index)) admits

private theorem foldr_add_split {ι : Type} (f g : ι → selection.Carrier) :
    (indices : List ι) →
      indices.foldr
          (fun i acc =>
            Probability.Real.Construction.Dedekind.add
              (Probability.Real.Construction.Dedekind.add (f i) (g i)) acc)
          (selection.ofRat 0) =
        Probability.Real.Construction.Dedekind.add
          (indices.foldr
            (fun i acc => Probability.Real.Construction.Dedekind.add (f i) acc)
            (selection.ofRat 0))
          (indices.foldr
            (fun i acc => Probability.Real.Construction.Dedekind.add (g i) acc)
            (selection.ofRat 0))
  | [] => by simp only [List.foldr_nil, ofRat_zero, add_zero]
  | i :: rest => by
      simp only [List.foldr_cons, foldr_add_split f g rest]
      rw [add_assoc (f i), ← add_assoc (g i), add_comm (g i), add_assoc, ← add_assoc]

private theorem dotGeneral_project_eval {lhsShape rhsShape outShape : Shape} {domain : Domain}
    (spec : DotGeneralSpec) (row : domain.numericRow = true)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (pure : Pure (Core.Body.dotGeneral (context := Core.dualCtx context) spec row valid))
    (lhsJets : Shape.Index lhsShape → (Core.JetAt domain).denote base)
    (rhsJets : Shape.Index rhsShape → (Core.JetAt domain).denote base)
    (outIdx : Shape.Index outShape) :
    projectJet ((Core.Body.dotGeneral spec row valid).eval base pure ((lhsJets, rhsJets), dual) outIdx) =
      (reduceScalar .sum (fun k =>
          base.mul (lhsJets (spec.lhsIndex valid.down outIdx k)).1.val
            (rhsJets (spec.rhsIndex valid.down outIdx k)).1.val),
       base.add
        (reduceScalar .sum (fun k =>
          base.mul (lhsJets (spec.lhsIndex valid.down outIdx k)).2.val
            (rhsJets (spec.rhsIndex valid.down outIdx k)).1.val))
        (reduceScalar .sum (fun k =>
          base.mul (lhsJets (spec.lhsIndex valid.down outIdx k)).1.val
            (rhsJets (spec.rhsIndex valid.down outIdx k)).2.val))) := by
  simp only [Core.Body.dotGeneral, Core.Body.primals, Core.Body.tangents, Core.Body.realPrimals,
    Phrase.weaken, phrase_walk, Syntax.Binding.Renaming.weaken,
    Core.widenValue_eval_val, phrase_eval, Var.get, projectJet,
    Base.dotGeneral, Base.dotGeneralAt, BinaryOp.eval,
    reduceAt_val (domain := domain) row, reduceAt_val (domain := .all) rfl]

private theorem scatterAdd_project_eval {targetShape updateShape : Shape} {domain : Domain}
    (row : domain.numericRow = true)
    (pure : Pure (Core.Body.scatterAdd (context := Core.dualCtx context)
      (targetShape := targetShape) (updateShape := updateShape) row))
    (baseJets : Shape.Index targetShape → (Core.JetAt domain).denote base)
    (idxVal : Shape.Index updateShape → Shape.Index targetShape)
    (updJets : Shape.Index updateShape → (Core.JetAt domain).denote base)
    (position : Shape.Index targetShape) :
    projectJet ((Core.Body.scatterAdd row).eval base pure ((baseJets, idxVal, updJets), dual) position) =
      (base.add (baseJets position).1.val
        (reduceScalar .sum (fun u =>
          if Shape.indexEqual targetShape (idxVal u) position then (updJets u).1.val
          else selection.ofRat 0)),
       base.add (baseJets position).2.val
        (reduceScalar .sum (fun u =>
          if Shape.indexEqual targetShape (idxVal u) position then (updJets u).2.val
          else selection.ofRat 0))) := by
  simp only [Core.Body.scatterAdd, Core.Body.primals, Core.Body.tangents,
    Phrase.weaken, phrase_walk, Syntax.Binding.Renaming.weaken,
    phrase_eval, Var.get, projectJet, Base.scatterAdd,
    Base.scatterAddAt, reduceAt_val (domain := domain) row, reduceAt_val (domain := .all) rfl]
  refine Prod.ext (congrArg (base.add _) (congrArg (reduceScalar .sum) (funext fun u => ?_)))
    (congrArg (base.add _) (congrArg (reduceScalar .sum) (funext fun u => ?_)))
  · cases Shape.indexEqual targetShape (idxVal u) position <;> rfl
  · cases Shape.indexEqual targetShape (idxVal u) position <;> rfl

theorem dotGeneral_scalar {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    {lhs : selection.Carrier → Shape.Index lhsShape → selection.Carrier}
    {rhs : selection.Carrier → Shape.Index rhsShape → selection.Carrier}
    {lhsJet : Shape.Index lhsShape → selection.Carrier × selection.Carrier}
    {rhsJet : Shape.Index rhsShape → selection.Carrier × selection.Carrier}
    (lhsRelated : ∀ i, ScalarJetRelated side (fun s => lhs s i) (lhsJet i))
    (rhsRelated : ∀ j, ScalarJetRelated side (fun s => rhs s j) (rhsJet j))
    (outIdx : Shape.Index outShape) :
    ScalarJetRelated side
      (fun s => reduceScalar .sum (fun k =>
        base.mul (lhs s (spec.lhsIndex valid outIdx k)) (rhs s (spec.rhsIndex valid outIdx k))))
      (reduceScalar .sum (fun k =>
          base.mul (lhsJet (spec.lhsIndex valid outIdx k)).1 (rhsJet (spec.rhsIndex valid outIdx k)).1),
       base.add
        (reduceScalar .sum (fun k =>
          base.mul (lhsJet (spec.lhsIndex valid outIdx k)).2 (rhsJet (spec.rhsIndex valid outIdx k)).1))
        (reduceScalar .sum (fun k =>
          base.mul (lhsJet (spec.lhsIndex valid outIdx k)).1 (rhsJet (spec.rhsIndex valid outIdx k)).2))) := by
  have sumRel := Relation.Related.real_fold_sum
    (values := fun s k =>
      Probability.Real.Construction.Dedekind.mul
        (lhs s (spec.lhsIndex valid outIdx k)) (rhs s (spec.rhsIndex valid outIdx k)))
    (jets := fun k =>
      (Probability.Real.Construction.Dedekind.mul
          (lhsJet (spec.lhsIndex valid outIdx k)).1 (rhsJet (spec.rhsIndex valid outIdx k)).1,
       Probability.Real.Construction.Dedekind.add
          (Probability.Real.Construction.Dedekind.mul
            (lhsJet (spec.lhsIndex valid outIdx k)).2 (rhsJet (spec.rhsIndex valid outIdx k)).1)
          (Probability.Real.Construction.Dedekind.mul
            (lhsJet (spec.lhsIndex valid outIdx k)).1 (rhsJet (spec.rhsIndex valid outIdx k)).2)))
    (fun k => Relation.Related.real_mul
      (lhsRelated (spec.lhsIndex valid outIdx k))
      (rhsRelated (spec.rhsIndex valid outIdx k)))
    (Shape.enumerate (spec.contractShape lhsShape))
  simp only [foldr_add_split] at sumRel
  exact sumRel

theorem dotGeneral_real {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : context ⊢ ℝ^lhsShape) (rhs : context ⊢ ℝ^rhsShape)
    (pure : Pure (Phrase.dotGeneral spec (.real .all rfl) valid lhs rhs))
    (lhsRelated : Relation.ValueRelated side lhs (Pure.left pure) curve dual)
    (rhsRelated : Relation.ValueRelated side rhs (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.dotGeneral spec (.real .all rfl) valid lhs rhs) pure curve dual := by
  intro outIdx
  apply Relation.RelatedReal.all_iff_scalar.mpr
  change ScalarJetRelated side _
    (projectJet ((Core.dualValue (Phrase.dotGeneral spec (.real .all rfl) valid lhs rhs)).eval base
      (Core.dualValue_pure pure) dual outIdx))
  simp only [Core.dualValue, Core.dualPhrase, Core.Numeric.dualDotGeneral, Core.dualCast,
    Core.binary, Ty.share, phrase_eval, Base.dotGeneral, Base.dotGeneralAt,
    reduceAt_val (domain := .all) rfl]
  rw [dotGeneral_project_eval spec rfl valid]
  exact dotGeneral_scalar spec valid.down
    (fun i => Relation.RelatedReal.all_iff_scalar.mp (lhsRelated i))
    (fun j => Relation.RelatedReal.all_iff_scalar.mp (rhsRelated j))
    outIdx

theorem dotGeneral_nnreal {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : context ⊢ ℝ≥0^lhsShape) (rhs : context ⊢ ℝ≥0^rhsShape)
    (pure : Pure (Phrase.dotGeneral spec (.real .nonneg rfl) valid lhs rhs))
    (lhsRelated : Relation.ValueRelated side lhs (Pure.left pure) curve dual)
    (rhsRelated : Relation.ValueRelated side rhs (Pure.right pure) curve dual) :
    Relation.ValueRelated side (Phrase.dotGeneral spec (.real .nonneg rfl) valid lhs rhs) pure curve dual := by
  intro outIdx
  apply Relation.RelatedReal.nonneg_iff_scalar.mpr
  change NonnegativeJetRelated side _
    (projectJet ((Core.dualValue (Phrase.dotGeneral spec (.real .nonneg rfl) valid lhs rhs)).eval base
      (Core.dualValue_pure pure) dual outIdx))
  simp only [NonnegativeJetRelated, Core.dualValue, Core.dualPhrase, Core.Numeric.dualDotGeneral,
    Core.dualCast, Core.binary, Ty.share, phrase_eval, Base.dotGeneral, Base.dotGeneralAt,
    reduceAt_val (domain := .nonneg) rfl]
  rw [dotGeneral_project_eval spec rfl valid]
  exact dotGeneral_scalar spec valid.down
    (fun i => Relation.RelatedReal.nonneg_iff_scalar.mp (lhsRelated i))
    (fun j => Relation.RelatedReal.nonneg_iff_scalar.mp (rhsRelated j))
    outIdx

theorem scatterAdd_scalar {targetShape updateShape : Shape}
    {baseCurve : selection.Carrier → Shape.Index targetShape → selection.Carrier}
    {idxCurve : selection.Carrier → Shape.Index updateShape → Shape.Index targetShape}
    {updCurve : selection.Carrier → Shape.Index updateShape → selection.Carrier}
    {baseJet : Shape.Index targetShape → selection.Carrier × selection.Carrier}
    {idxDual : Shape.Index updateShape → Shape.Index targetShape}
    {updJet : Shape.Index updateShape → selection.Carrier × selection.Carrier}
    (baseRelated : ∀ i, ScalarJetRelated side (fun s => baseCurve s i) (baseJet i))
    (idxRelated : ∀ u, Relation.LocallyConstant side (fun s => idxCurve s u) ∧ idxCurve zero u = idxDual u)
    (updRelated : ∀ u, ScalarJetRelated side (fun s => updCurve s u) (updJet u))
    (position : Shape.Index targetShape) :
    ScalarJetRelated side
      (fun s => base.add (baseCurve s position) (reduceScalar .sum fun u =>
        if Shape.indexEqual targetShape (idxCurve s u) position then updCurve s u
        else selection.ofRat 0))
      (base.add (baseJet position).1 (reduceScalar .sum fun u =>
          if Shape.indexEqual targetShape (idxDual u) position then (updJet u).1
          else selection.ofRat 0),
       base.add (baseJet position).2 (reduceScalar .sum fun u =>
          if Shape.indexEqual targetShape (idxDual u) position then (updJet u).2
          else selection.ofRat 0)) := by
  have allConst : NearZeroOn side fun s =>
      ∀ u ∈ Shape.enumerate updateShape, idxCurve s u = idxCurve zero u :=
    near_all (fun u s => idxCurve s u = idxCurve zero u) (Shape.enumerate updateShape)
      (fun u _ => (idxRelated u).1)
  have fixedRel : ScalarJetRelated side
      (fun s => base.add (baseCurve s position) (reduceScalar .sum fun u =>
        if Shape.indexEqual targetShape (idxDual u) position then updCurve s u
        else selection.ofRat 0))
      (base.add (baseJet position).1 (reduceScalar .sum fun u =>
          if Shape.indexEqual targetShape (idxDual u) position then (updJet u).1
          else selection.ofRat 0),
       base.add (baseJet position).2 (reduceScalar .sum fun u =>
          if Shape.indexEqual targetShape (idxDual u) position then (updJet u).2
          else selection.ofRat 0)) := by
    have termRel : ∀ u, ScalarJetRelated side
        (fun s => if Shape.indexEqual targetShape (idxDual u) position then updCurve s u
          else selection.ofRat 0)
        (if Shape.indexEqual targetShape (idxDual u) position then (updJet u).1 else selection.ofRat 0,
         if Shape.indexEqual targetShape (idxDual u) position then (updJet u).2 else selection.ofRat 0) := by
      intro u
      cases Shape.indexEqual targetShape (idxDual u) position with
      | true => exact updRelated u
      | false => exact ⟨rfl, const_slope (selection.ofRat 0)⟩
    exact Relation.Related.real_add (baseRelated position)
      (Relation.Related.real_fold_sum termRel (Shape.enumerate updateShape))
  refine ScalarJetRelated.congr_near (allConst.mono fun s hs => ?_) fixedRel
  apply congrArg (base.add (baseCurve s position))
  apply congrArg (reduceScalar .sum)
  funext u
  rw [hs u (Shape.mem_enumerate updateShape u), (idxRelated u).2]

theorem scatterAdd_real {targetShape updateShape : Shape}
    (baseTensor : context ⊢ ℝ^targetShape)
    (indices : context ⊢ (Fin targetShape)^updateShape)
    (updates : context ⊢ ℝ^updateShape)
    (pure : Pure (Phrase.scatterAdd (.real .all rfl) baseTensor indices updates))
    (baseRelated : Relation.ValueRelated side baseTensor (Pure.left pure) curve dual)
    (idxRelated : Relation.ValueRelated side indices (Pure.left (Pure.right pure)) curve dual)
    (updRelated : Relation.ValueRelated side updates (Pure.right (Pure.right pure)) curve dual) :
    Relation.ValueRelated side (Phrase.scatterAdd (.real .all rfl) baseTensor indices updates) pure curve dual := by
  intro position
  apply Relation.RelatedReal.all_iff_scalar.mpr
  change ScalarJetRelated side _
    (projectJet ((Core.dualValue (Phrase.scatterAdd (.real .all rfl) baseTensor indices updates)).eval base
      (Core.dualValue_pure pure) dual position))
  simp only [Core.dualValue, Core.dualPhrase, Core.Numeric.dualScatterAdd, Core.dualCast,
    Core.unary, Ty.share, phrase_eval, Base.scatterAdd, Base.scatterAddAt,
    reduceAt_val (domain := .all) rfl]
  rw [scatterAdd_project_eval rfl]
  have raw := scatterAdd_scalar
    (fun i => Relation.RelatedReal.all_iff_scalar.mp (baseRelated i))
    idxRelated
    (fun u => Relation.RelatedReal.all_iff_scalar.mp (updRelated u))
    position
  refine ScalarJetRelated.congr_near (NearZeroOn.of_forall fun s => ?_) raw
  apply congrArg (base.add _)
  apply congrArg (reduceScalar .sum)
  funext u
  cases Shape.indexEqual targetShape (indices.eval base (Pure.left (Pure.right pure)) (curve s) u) position <;> rfl

theorem scatterAdd_nnreal {targetShape updateShape : Shape}
    (baseTensor : context ⊢ ℝ≥0^targetShape)
    (indices : context ⊢ (Fin targetShape)^updateShape)
    (updates : context ⊢ ℝ≥0^updateShape)
    (pure : Pure (Phrase.scatterAdd (.real .nonneg rfl) baseTensor indices updates))
    (baseRelated : Relation.ValueRelated side baseTensor (Pure.left pure) curve dual)
    (idxRelated : Relation.ValueRelated side indices (Pure.left (Pure.right pure)) curve dual)
    (updRelated : Relation.ValueRelated side updates (Pure.right (Pure.right pure)) curve dual) :
    Relation.ValueRelated side (Phrase.scatterAdd (.real .nonneg rfl) baseTensor indices updates) pure curve dual := by
  intro position
  apply Relation.RelatedReal.nonneg_iff_scalar.mpr
  change NonnegativeJetRelated side _
    (projectJet ((Core.dualValue (Phrase.scatterAdd (.real .nonneg rfl) baseTensor indices updates)).eval base
      (Core.dualValue_pure pure) dual position))
  simp only [NonnegativeJetRelated, Core.dualValue, Core.dualPhrase, Core.Numeric.dualScatterAdd,
    Core.dualCast, Core.unary, Ty.share, phrase_eval, Base.scatterAdd, Base.scatterAddAt,
    reduceAt_val (domain := .nonneg) rfl]
  rw [scatterAdd_project_eval rfl]
  have raw := scatterAdd_scalar
    (fun i => Relation.RelatedReal.nonneg_iff_scalar.mp (baseRelated i))
    idxRelated
    (fun u => Relation.RelatedReal.nonneg_iff_scalar.mp (updRelated u))
    position
  refine ScalarJetRelated.congr_near (NearZeroOn.of_forall fun s => ?_) raw
  apply congrArg (base.add _)
  apply congrArg (reduceScalar .sum)
  funext u
  cases Shape.indexEqual targetShape (indices.eval base (Pure.left (Pure.right pure)) (curve s) u) position <;> rfl

theorem widenRefl (domain : Domain) (child : context ⊢ (.real domain))
    (pure : Pure (Phrase.widen (Domain.le_refl domain) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (Domain.le_refl domain) child) pure curve dual := by
  cases domain <;>
    simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual,
      phrase_eval, UnaryOp.eval, id] at * <;>
    exact childRelated

theorem positiveToAboveMinusOne (child : context ⊢ (.real .positive))
    (pure : Pure (Phrase.widen (d := .positive) (e := .aboveMinusOne)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side
      (Phrase.widen (d := .positive) (e := .aboveMinusOne) (by decide) child) pure curve dual := by
  have childRaw := Relation.RelatedReal.positive_iff_scalar.mp childRelated
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual, Core.unary,
    Ty.share, Core.Body.widen, phrase_eval, UnaryOp.eval, Var.get]
  apply Relation.RelatedReal.aboveMinusOne_iff_scalar.mpr
  refine ⟨Subtype.ext ?_, childRaw.2⟩
  exact congrArg (fun value : base.Refined .positive => value.val) childRaw.1

theorem nonnegativeToAboveMinusOne (child : context ⊢ (.real .nonneg))
    (pure : Pure (Phrase.widen (d := .nonneg) (e := .aboveMinusOne)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen (d := .nonneg) (e := .aboveMinusOne)
        (by decide) child) pure curve dual := by
  have childRaw := Relation.RelatedReal.nonneg_iff_scalar.mp childRelated
  have nonnegative : le zero
      ((Core.dualValue child).eval base (Core.dualValue_pure (unary_child_pure pure)) dual).1.val :=
    (congrArg (fun value : selection.Carrier => le zero value) childRaw.1).mp
      (child.eval base (unary_child_pure pure) (curve zero)).property
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual, Core.unary,
    Ty.share, Core.Body.widen, phrase_eval, UnaryOp.eval, Var.get]
  apply Relation.RelatedReal.aboveMinusOne_iff_scalar.mpr
  refine ⟨Subtype.ext ?_, childRaw.2⟩
  exact childRaw.1

theorem intervalToAboveMinusOne (child : context ⊢ (.real .unitInterval))
    (pure : Pure (Phrase.widen (d := .unitInterval) (e := .aboveMinusOne)
      (by decide) child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side
      (Phrase.widen (d := .unitInterval) (e := .aboveMinusOne)
        (by decide) child) pure curve dual := by
  have childRaw := Relation.Related.interval_to_real childRelated
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual, phrase_eval,
    UnaryOp.eval, LiteralForm.denote]
  apply Relation.RelatedReal.aboveMinusOne_iff_scalar.mpr
  exact ⟨Subtype.ext childRaw.1, childRaw.2⟩

theorem widen {d e : Domain} (le : d ≤ e) (child : context ⊢ (.real d))
    (pure : Pure (Phrase.widen le child))
    (childRelated : Relation.ValueRelated side child (unary_child_pure pure) curve dual) :
    Relation.ValueRelated side (Phrase.widen le child) pure curve dual := by
  cases d <;> cases e <;> cases le
  all_goals first
    | exact widenRefl _ child pure childRelated
    | exact intervalToReal child pure childRelated
    | exact intervalToNNReal child pure childRelated
    | exact nnrealToReal child pure childRelated
    | exact positiveToReal child pure childRelated
    | exact positiveToNNReal child pure childRelated
    | exact positiveToNonzero child pure childRelated
    | exact nonzeroToReal child pure childRelated
    | exact aboveMinusOneToReal child pure childRelated
    | exact positiveToAboveMinusOne child pure childRelated
    | exact nonnegativeToAboveMinusOne child pure childRelated
    | exact intervalToAboveMinusOne child pure childRelated

theorem classifyAll (child : context ⊢ (.real .all)) (pure : Pure (Phrase.classify .all child))
    (childRelated : Relation.ValueRelated side child pure curve dual) :
    Relation.ValueRelated side (Phrase.classify .all child) pure curve dual := by
  have classified (value : base.Refined .all) : base.classify .all value.val = Sum.inr value :=
    classify_of_holds value.property
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual, Core.unary,
    Ty.share, phrase_eval, UnaryOp.eval, Var.get]
  rw [classified]
  exact ⟨fun step => child.eval base pure (curve step),
    NearZeroOn.of_forall (fun step => classified _), childRelated⟩

theorem classifyInterval (child : context ⊢ (.real .all))
    (pure : Pure (Phrase.classify .unitInterval child))
    (childRelated : Relation.ValueRelated side child pure curve dual)
    (site : Relation.LocallyConstant side
      (fun step => base.classify .unitInterval (child.eval base pure (curve step)).val)) :
    Relation.ValueRelated side (Phrase.classify .unitInterval child) pure curve dual := by
  have childRaw := Relation.RelatedReal.all_iff_scalar.mp childRelated
  have related := Relation.Related.intervalSum_of_locallyConstant site
    (congrArg (base.classify .unitInterval) childRaw.1)
  simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual, Core.unary,
    Ty.share, phrase_eval, UnaryOp.eval, Var.get]
  split <;> rename_i answered <;> simp only [answered] at related <;> exact related

theorem lt (domain : Domain) (left right : context ⊢ (.real domain))
    (pure : Pure (Phrase.lt domain left right))
    (leftRelated : Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : Relation.ValueRelated side right (Pure.right pure) curve dual)
    (site : domain = .unitInterval ∨
      (left.eval base (Pure.left pure) (curve zero)).val ≠
        (right.eval base (Pure.right pure) (curve zero)).val ∨
      Relation.LocallyConstant side (fun step =>
        base.lt (left.eval base (Pure.left pure) (curve step)).val
          (right.eval base (Pure.right pure) (curve step)).val)) :
    Relation.ValueRelated side (Phrase.lt domain left right) pure curve dual := by
  cases domain with
  | unitInterval => exact intervalLt left right pure leftRelated rightRelated
  | all =>
      exact realLt left right pure leftRelated rightRelated
        (site.resolve_left (fun impossible => by cases impossible))
  | nonneg =>
      have fact := site.resolve_left (fun impossible => by cases impossible)
      have leftRaw := Relation.RelatedReal.nonneg_iff_scalar.mp leftRelated
      have rightRaw := Relation.RelatedReal.nonneg_iff_scalar.mp rightRelated
      have leftScalar := leftRaw
      have rightScalar := rightRaw
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact fact.elim (Relation.Related.realLt leftScalar rightScalar) (fun constant =>
        ⟨constant,
          (congr (congrArg base.lt leftScalar.1) rightScalar.1 : base.lt
              (left.eval base (Pure.left pure) (curve zero)).val
              (right.eval base (Pure.right pure) (curve zero)).val =
            base.lt
              ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).1.val
              ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure))
                dual).1.val)⟩)
  | positive =>
      have fact := site.resolve_left (fun impossible => by cases impossible)
      have leftRaw := Relation.RelatedReal.positive_iff_scalar.mp leftRelated
      have rightRaw := Relation.RelatedReal.positive_iff_scalar.mp rightRelated
      have leftScalar : ScalarJetRelated side
          (fun step => (left.eval base (Pure.left pure) (curve step)).val)
          (((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).1.val,
            ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).2.val) :=
        ⟨congrArg Subtype.val leftRaw.1, leftRaw.2⟩
      have rightScalar : ScalarJetRelated side
          (fun step => (right.eval base (Pure.right pure) (curve step)).val)
          (((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure)) dual).1.val,
            ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure))
              dual).2.val) := ⟨congrArg Subtype.val rightRaw.1, rightRaw.2⟩
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact fact.elim (Relation.Related.realLt leftScalar rightScalar) (fun constant =>
        ⟨constant,
          (congr (congrArg base.lt leftScalar.1) rightScalar.1 : base.lt
              (left.eval base (Pure.left pure) (curve zero)).val
              (right.eval base (Pure.right pure) (curve zero)).val =
            base.lt
              ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).1.val
              ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure))
                dual).1.val)⟩)
  | nonzero =>
      have fact := site.resolve_left (fun impossible => by cases impossible)
      have leftRaw := Relation.RelatedReal.nonzero_iff_scalar.mp leftRelated
      have rightRaw := Relation.RelatedReal.nonzero_iff_scalar.mp rightRelated
      have leftScalar : ScalarJetRelated side
          (fun step => (left.eval base (Pure.left pure) (curve step)).val)
          (((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).1.val,
            ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).2.val) :=
        ⟨congrArg Subtype.val leftRaw.1, leftRaw.2⟩
      have rightScalar : ScalarJetRelated side
          (fun step => (right.eval base (Pure.right pure) (curve step)).val)
          (((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure)) dual).1.val,
            ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure))
              dual).2.val) := ⟨congrArg Subtype.val rightRaw.1, rightRaw.2⟩
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact fact.elim (Relation.Related.realLt leftScalar rightScalar) (fun constant =>
        ⟨constant,
          (congr (congrArg base.lt leftScalar.1) rightScalar.1 : base.lt
              (left.eval base (Pure.left pure) (curve zero)).val
              (right.eval base (Pure.right pure) (curve zero)).val =
            base.lt
              ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).1.val
              ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure))
                dual).1.val)⟩)
  | aboveMinusOne =>
      have fact := site.resolve_left (fun impossible => by cases impossible)
      have leftRaw := Relation.RelatedReal.aboveMinusOne_iff_scalar.mp leftRelated
      have rightRaw := Relation.RelatedReal.aboveMinusOne_iff_scalar.mp rightRelated
      have leftScalar : ScalarJetRelated side
          (fun step => (left.eval base (Pure.left pure) (curve step)).val)
          (((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).1.val,
            ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).2.val) :=
        ⟨congrArg Subtype.val leftRaw.1, leftRaw.2⟩
      have rightScalar : ScalarJetRelated side
          (fun step => (right.eval base (Pure.right pure) (curve step)).val)
          (((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure)) dual).1.val,
            ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure))
              dual).2.val) := ⟨congrArg Subtype.val rightRaw.1, rightRaw.2⟩
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact fact.elim (Relation.Related.realLt leftScalar rightScalar) (fun constant =>
        ⟨constant,
          (congr (congrArg base.lt leftScalar.1) rightScalar.1 : base.lt
              (left.eval base (Pure.left pure) (curve zero)).val
              (right.eval base (Pure.right pure) (curve zero)).val =
            base.lt
              ((Core.dualValue left).eval base (Core.dualValue_pure (Pure.left pure)) dual).1.val
              ((Core.dualValue right).eval base (Core.dualValue_pure (Pure.right pure))
                dual).1.val)⟩)

end Case

theorem UnaryOp.dual_related {context : Ctx} {curve : selection.Carrier → Env base context}
    {dual : Env base (Core.dualCtx context)} {argument result : Ty} (op : UnaryOp argument result)
    (child : context ⊢ argument) (pure : Pure (Phrase.unary op child))
    (view : Admissibility.OuterView side curve) {operand : Prop}
    (childRelated : operand → Relation.ValueRelated side child pure curve dual)
    (admits : Admissibility.UnaryOp.Admissible side op operand
      (fun outer => child.eval base pure (view.lift outer)) (view.outerCurve zero)) :
    Relation.ValueRelated side (Phrase.unary op child) pure curve dual := by
  have start := view.start
  cases op with
  | widen le => exact Case.widen le child pure (childRelated admits)
  | clamp =>
      exact Case.toNNReal child pure (childRelated admits.1)
        (Admissibility.KinkFree.imp
          (fun site =>
            site.imp (fun away => start ▸ away) (fun steady =>
              view.steady (reading := fun environment => (child.eval base pure environment).val)
                steady))
          admits.2)
  | classify domain =>
      cases domain with
      | all => exact Case.classifyAll child pure (childRelated admits)
      | unitInterval =>
          exact Case.classifyInterval child pure (childRelated admits.1)
            (view.steady
              (reading := fun environment =>
                base.classify .unitInterval (child.eval base pure environment).val)
              admits.2)
      | nonneg =>
          exact Case.classifyNNReal child pure (childRelated admits.1)
            (admits.2.imp (fun away => start ▸ away) (fun steady =>
              view.steady (reading := fun environment => (child.eval base pure environment).val)
                steady))
      | positive =>
          exact Case.toPositive child pure (childRelated admits.1)
            (admits.2.imp (fun away => start ▸ away) (fun steady =>
              view.steady (reading := fun environment => (child.eval base pure environment).val)
                steady))
      | nonzero =>
          exact Case.classifyNonzero child pure (childRelated admits.1)
            (admits.2.imp (fun away => start ▸ away) (fun steady =>
              view.steady (reading := fun environment => (child.eval base pure environment).val)
                steady))
      | aboveMinusOne =>
          exact Case.classifyAboveMinusOne child pure (childRelated admits.1)
            (admits.2.imp (fun away => start ▸ away) (fun steady =>
              view.steady (reading := fun environment => (child.eval base pure environment).val)
                steady))
  | @sqrt d r row =>
      cases d <;> cases r <;> cases row
      · exact Case.nnrealSqrt child pure (childRelated admits.1)
          (admits.2.imp (fun away => start ▸ away)
            (fun steady => view.steady (reading := child.eval base pure) steady))
      · exact Case.positiveSqrt child pure (childRelated admits)
  | exp => exact Case.expPositive child pure (childRelated admits)
  | log => exact Case.logPositive child pure (childRelated admits)
  | log1p => exact Case.log1pAboveMinusOne child pure (childRelated admits)
  | natToReal =>
      have childHolds := childRelated admits
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual,
        phrase_eval, UnaryOp.eval, LiteralForm.denote]
      apply Relation.RelatedReal.all_iff_scalar.mpr
      exact ⟨congrArg (fun n : Nat => base.rat (n : Rat)) childHolds.2,
        (const_slope ((fun n : Nat => base.rat (n : Rat))
            (child.eval base pure (curve zero)))).congr_near_zero
          (childHolds.1.mono
            (fun _ equal => (congrArg (fun n : Nat => base.rat (n : Rat)) equal).symm))⟩
  | natFloor =>
      have childRaw := Relation.RelatedReal.all_iff_scalar.mp (childRelated admits.1)
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual,
        phrase_eval, UnaryOp.eval]
      exact admits.2.elim (fun away => Relation.Related.natFloor childRaw (start ▸ away))
        (fun steady =>
          ⟨view.steady
              (reading := fun environment => base.natFloor (child.eval base pure environment).val)
              steady,
            congrArg base.natFloor childRaw.1⟩)
  | neg => exact Case.realNeg child pure (childRelated admits)
  | lgamma =>
      have childRaw := Relation.RelatedReal.positive_iff_scalar.mp (childRelated admits.1)
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual,
        phrase_eval, UnaryOp.eval, LiteralForm.denote]
      apply Relation.RelatedReal.all_iff_scalar.mpr
      exact ⟨congrArg base.lgamma childRaw.1,
        (const_slope (base.lgamma (child.eval base pure (curve zero)))).congr_near_zero
          ((view.steady
              (reading := fun environment => base.lgamma (child.eval base pure environment))
              admits.2).mono
            (fun _ equal => equal.symm))⟩
  | sin => exact Case.sin child pure (childRelated admits)
  | cos => exact Case.cos child pure (childRelated admits)
  | atan => exact Case.atan child pure (childRelated admits)
  | normalCdf =>
      have childRaw := Relation.RelatedReal.all_iff_scalar.mp (childRelated admits.1)
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual,
        phrase_eval, UnaryOp.eval]
      exact ⟨view.steady
          (reading := fun environment =>
            UnaryOp.eval base .normalCdf (child.eval base pure environment))
          admits.2,
        Subtype.ext (congrArg base.normalCdf childRaw.1)⟩
  | logNormalCdf => exact Case.logNormalCdf child pure (childRelated admits)
  | tanh => exact Case.tanh child pure (childRelated admits)
  | logistic =>
      have childRaw := Relation.RelatedReal.all_iff_scalar.mp (childRelated admits.1)
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.UnaryOp.dual,
        phrase_eval, UnaryOp.eval]
      exact ⟨view.steady
          (reading := fun environment =>
            UnaryOp.eval base .logistic (child.eval base pure environment))
          admits.2,
        Subtype.ext (congrArg base.logistic childRaw.1)⟩

theorem BinaryOp.dual_related {context : Ctx} {curve : selection.Carrier → Env base context}
    {dual : Env base (Core.dualCtx context)} {leftType rightType result : Ty}
    (op : BinaryOp leftType rightType result) (left : context ⊢ leftType)
    (right : context ⊢ rightType) (pure : Pure (Phrase.binary op left right))
    (view : Admissibility.OuterView side curve) {leftFacts rightFacts : Prop}
    (leftRelated : leftFacts → Relation.ValueRelated side left (Pure.left pure) curve dual)
    (rightRelated : rightFacts → Relation.ValueRelated side right (Pure.right pure) curve dual)
    (admits : Admissibility.BinaryOp.Admissible side op leftFacts rightFacts
      (fun outer => left.eval base (Pure.left pure) (view.lift outer))
      (fun outer => right.eval base (Pure.right pure) (view.lift outer)) (view.outerCurve zero)) :
    Relation.ValueRelated side (Phrase.binary op left right) pure curve dual := by
  have start := view.start
  cases op with
  | @add d e r row =>
      exact Case.add row left right pure (leftRelated admits.1) (rightRelated admits.2)
  | @mul d e r row =>
      exact Case.mul row left right pure (leftRelated admits.1) (rightRelated admits.2)
  | @div d e r row =>
      exact Case.div row left right pure (leftRelated admits.1) (rightRelated admits.2)
  | sub => exact Case.realSub left right pure (leftRelated admits.1) (rightRelated admits.2)
  | lt domain =>
      cases domain
      case unitInterval =>
          exact Case.lt .unitInterval left right pure (leftRelated admits.1) (rightRelated admits.2) (Or.inl rfl)
      all_goals
          exact Case.lt _ left right pure (leftRelated admits.1) (rightRelated admits.2.1)
            (Or.inr (admits.2.2.imp (fun apart => start ▸ apart) (fun steady =>
              view.steady (reading := fun environment => base.lt
                (left.eval base (Pure.left pure) environment).val
                (right.eval base (Pure.right pure) environment).val) steady)))
  | natEq =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact ⟨Relation.LocallyConstant.combine Nat.beq l.1 r.1, congr (congrArg Nat.beq l.2) r.2⟩
  | natAdd =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact ⟨Relation.LocallyConstant.combine Nat.add l.1 r.1, congr (congrArg Nat.add l.2) r.2⟩
  | natSub =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact ⟨Relation.LocallyConstant.combine Nat.sub l.1 r.1, congr (congrArg Nat.sub l.2) r.2⟩
  | natMul =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact ⟨Relation.LocallyConstant.combine Nat.mul l.1 r.1, congr (congrArg Nat.mul l.2) r.2⟩
  | natDiv =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact ⟨Relation.LocallyConstant.combine Nat.div l.1 r.1, congr (congrArg Nat.div l.2) r.2⟩
  | natMod =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact ⟨Relation.LocallyConstant.combine Nat.mod l.1 r.1, congr (congrArg Nat.mod l.2) r.2⟩
  | natLt =>
      have l := leftRelated admits.1
      have r := rightRelated admits.2
      simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, Core.BinaryOp.dual,
        phrase_eval, BinaryOp.eval]
      exact ⟨Relation.LocallyConstant.combine Nat.blt l.1 r.1, congr (congrArg Nat.blt l.2) r.2⟩

def RelatedMotive (side : Side) {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Prop
  | .val _, phrase =>
      ∀ (pure : Pure phrase) (curve : selection.Carrier → Env base context)
        (dual : Env base (Core.dualCtx context)),
        Relation.EnvRelated side context curve dual →
          ∀ view : Admissibility.OuterView side curve,
            Admissibility.AdmissibleVia side view.lift phrase pure (view.outerCurve zero) →
              Relation.ValueRelated side phrase pure curve dual
  | .code _ _, _ => True
  | .args _, _ => True

@[trust_claim] theorem dual_phrase_related :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      RelatedMotive side phrase
  | _, _, .var boundVar =>
      fun _ _ _ related _ _ => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact Relation.EnvRelated.get boundVar related
  | _, _, .unit =>
      fun _ _ _ _ _ _ => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact ⟨Relation.LocallyConstant.const (), rfl⟩
  | _, _, .atomEq left right =>
      fun pure curve dual related view admits =>
        Case.atomEq left right pure
          (dual_phrase_related left (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related right (Pure.right pure) curve dual related view admits.2)
  | _, _, .indexEq left right =>
      fun pure curve dual related view admits =>
        Case.indexEq left right pure
          (dual_phrase_related left (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related right (Pure.right pure) curve dual related view admits.2)
  | _, _, .indexArith op left right =>
      fun pure curve dual related view admits =>
        Case.indexArith op left right pure
          (dual_phrase_related left (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related right (Pure.right pure) curve dual related view admits.2)
  | _, _, .nullary .pi =>
      fun _ _ _ _ _ _ => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact ⟨rfl, const_slope _⟩
  | _, _, .nullary (.positions shape) =>
      fun _ _ _ _ _ _ => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact indexList_related shape _
  | _, _, .literal form value =>
      fun _ _ _ _ _ _ => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact literalForm_related form value _
  | _, _, .pair left right =>
      fun pure curve dual related view admits => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact ⟨dual_phrase_related left (Pure.left pure) curve dual related view admits.1,
          dual_phrase_related right (Pure.right pure) curve dual related view admits.2⟩
  | _, _, .projectFirst child =>
      fun pure curve dual related view admits => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact (dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related view
          admits).1
  | _, _, .projectSecond child =>
      fun pure curve dual related view admits => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact (dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related view
          admits).2
  | _, _, .inl child =>
      fun pure curve dual related view admits => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact ⟨fun step => child.eval base (Pure.right (Pure.right pure)) (curve step),
          NearZeroOn.of_forall fun _ => rfl,
          dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related view admits⟩
  | _, _, .inr child =>
      fun pure curve dual related view admits => by
        simp only [Relation.ValueRelated, Core.dualValue, Core.dualPhrase, phrase_eval]
        exact ⟨fun step => child.eval base (Pure.right (Pure.right pure)) (curve step),
          NearZeroOn.of_forall fun _ => rfl,
          dual_phrase_related child (Pure.right (Pure.right pure)) curve dual related view admits⟩
  | _, _, .valueSumCases scrutinee left right =>
      fun pure curve dual related view admits =>
        Case.valueSumCases scrutinee left right pure
          (dual_phrase_related scrutinee (Pure.left pure) curve dual related view admits.1)
          (fun branch value branchRelated near =>
            dual_phrase_related left (Pure.left (Pure.right pure))
              (fun step => (branch step, curve step)) (value, dual) ⟨branchRelated, related⟩
              (view.armLeft scrutinee (Pure.left pure) near)
              (admits.2.1 (branch zero)
                (by rw [view.start]; exact NearZeroOn.at_zero near)))
          (fun branch value branchRelated near =>
            dual_phrase_related right (Pure.right (Pure.right pure))
              (fun step => (branch step, curve step)) (value, dual) ⟨branchRelated, related⟩
              (view.armRight scrutinee (Pure.left pure) near)
              (admits.2.2 (branch zero) (by rw [view.start]; exact NearZeroOn.at_zero near)))
  | _, _, .lam body =>
      fun pure curve dual related view admits => fun input dualInput inputRelated => by
        simp only [Core.dualValue, Core.dualPhrase, phrase_eval]
        exact dual_phrase_related body (Pure.right (Pure.right pure))
          (fun step => (input step, curve step)) (dualInput, dual) ⟨inputRelated, related⟩
          (view.extend inputRelated) (admits (input zero))
  | _, _, .app function argument =>
      fun pure curve dual related view admits =>
        Case.app function argument pure
          (dual_phrase_related function (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related argument (Pure.right pure) curve dual related view admits.2)
  | _, _, .ite condition left right =>
      fun pure curve dual related view admits =>
        Case.ite condition left right pure
          (dual_phrase_related condition (Pure.left pure) curve dual related view admits.1)
          (fun atTrue =>
            dual_phrase_related left (Pure.left (Pure.right pure)) curve dual related view
              (admits.2.1
                (by rw [view.start]; exact atTrue)))
          (fun atFalse =>
            dual_phrase_related right (Pure.right (Pure.right pure)) curve dual related view
              (admits.2.2 (by rw [view.start]; exact atFalse)))
  | _, _, .unary op child =>
      fun pure curve dual related view admits =>
        UnaryOp.dual_related op child pure view
          (dual_phrase_related child pure curve dual related view) admits
  | _, _, .binary op left right =>
      fun pure curve dual related view admits =>
        BinaryOp.dual_related op left right pure view
          (dual_phrase_related left (Pure.left pure) curve dual related view)
          (dual_phrase_related right (Pure.right pure) curve dual related view) admits
  | _, _, .reduce op (.real .all _) tensor =>
      fun pure curve dual related view admits =>
        Case.reduce_real op tensor pure
          (dual_phrase_related tensor pure curve dual related view admits.1)
          (by rw [← view.start]; exact admits.2)
  | _, _, .reduce op (.real .nonneg _) tensor =>
      fun pure curve dual related view admits =>
        Case.reduce_nnreal op tensor pure
          (dual_phrase_related tensor pure curve dual related view admits.1)
          (by rw [← view.start]; exact admits.2)
  | _, _, .reduce _ (.real .positive row) _ => nomatch row
  | _, _, .reduce _ (.real .nonzero row) _ => nomatch row
  | _, _, .reduce _ (.real .aboveMinusOne row) _ => nomatch row
  | _, _, .reduce _ (.real .unitInterval row) _ => nomatch row
  | _, _, .tabulate (shape := shape) body =>
      fun pure curve dual related view admits => fun index => by
        have indexRelated : Relation.Related side (.index shape) (fun _ => index) index :=
          ⟨Relation.LocallyConstant.const index, rfl⟩
        simp only [Core.dualValue, Core.dualPhrase, phrase_eval]
        exact dual_phrase_related body pure (fun step => (index, curve step)) (index, dual)
          ⟨indexRelated, related⟩ (view.extend indexRelated) (admits index)
  | _, _, .tensorIndex tensor index =>
      fun pure curve dual related view admits =>
        Case.tensorIndex tensor index pure
          (dual_phrase_related tensor (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related index (Pure.right pure) curve dual related view admits.2)
  | _, _, .dotGeneral spec (.real .all _) valid lhs rhs =>
      fun pure curve dual related view admits =>
        Case.dotGeneral_real spec valid lhs rhs pure
          (dual_phrase_related lhs (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related rhs (Pure.right pure) curve dual related view admits.2)
  | _, _, .dotGeneral spec (.real .nonneg _) valid lhs rhs =>
      fun pure curve dual related view admits =>
        Case.dotGeneral_nnreal spec valid lhs rhs pure
          (dual_phrase_related lhs (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related rhs (Pure.right pure) curve dual related view admits.2)
  | _, _, .dotGeneral _ (.real .positive row) _ _ _ => nomatch row
  | _, _, .dotGeneral _ (.real .nonzero row) _ _ _ => nomatch row
  | _, _, .dotGeneral _ (.real .aboveMinusOne row) _ _ _ => nomatch row
  | _, _, .dotGeneral _ (.real .unitInterval row) _ _ _ => nomatch row
  | _, _, .scatterAdd (.real .all _) baseTensor indices updates =>
      fun pure curve dual related view admits =>
        Case.scatterAdd_real baseTensor indices updates pure
          (dual_phrase_related baseTensor (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related indices (Pure.left (Pure.right pure)) curve dual related view admits.2.1)
          (dual_phrase_related updates (Pure.right (Pure.right pure)) curve dual related view admits.2.2)
  | _, _, .scatterAdd (.real .nonneg _) baseTensor indices updates =>
      fun pure curve dual related view admits =>
        Case.scatterAdd_nnreal baseTensor indices updates pure
          (dual_phrase_related baseTensor (Pure.left pure) curve dual related view admits.1)
          (dual_phrase_related indices (Pure.left (Pure.right pure)) curve dual related view admits.2.1)
          (dual_phrase_related updates (Pure.right (Pure.right pure)) curve dual related view admits.2.2)
  | _, _, .scatterAdd (.real .positive row) _ _ _ => nomatch row
  | _, _, .scatterAdd (.real .nonzero row) _ _ _ => nomatch row
  | _, _, .scatterAdd (.real .aboveMinusOne row) _ _ _ => nomatch row
  | _, _, .scatterAdd (.real .unitInterval row) _ _ _ => nomatch row
  | _, _, .roll child =>
      fun pure curve dual related view admits =>
        Relation.Case.roll child pure
          (dual_phrase_related child (Pure.right pure) curve dual related view admits)
  | _, _, .unroll child same =>
      fun pure curve dual related view admits =>
        Relation.Case.unroll child same pure
          (dual_phrase_related child (Pure.right pure) curve dual related view admits)
  | _, _, .fold algebra tree same =>
      fun pure curve dual related view admits =>
        Relation.Case.fold algebra tree same pure
          (dual_phrase_related algebra (Pure.left (Pure.right pure)) curve dual related view
            admits.1)
          (dual_phrase_related tree (Pure.right (Pure.right pure)) curve dual related view admits.2)
  | _, _, .thunk _ => fun pure => nomatch pure
  | _, _, .argsNil => True.intro
  | _, _, .argsCons _ _ => True.intro
  | _, _, .ret _ => True.intro
  | _, _, .prim _ _ => True.intro
  | _, _, .lift _ => True.intro
  | _, _, .bind _ _ => True.intro
  | _, _, .score _ => True.intro
  | _, _, .sumCases _ _ _ => True.intro
  | _, _, .superpose _ _ => True.intro
  | _, _, .mem _ _ => True.intro
  | _, _, .memRec _ _ _ _ => True.intro
  | _, _, .vmap _ _ => True.intro
  | _, _, .force _ => True.intro
  | _, _, .promote _ => True.intro
  | _, _, .fail => True.intro
  | _, _, .fix _ _ => True.intro
  | _, _, .rankFix _ _ _ _ => True.intro
  | _, _, .foldM _ _ _ => True.intro
  | _, _, .normalizeTotal _ => True.intro
termination_by structural _ _ phrase => phrase

@[trust_claim] theorem dualValue_related {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (pure : Pure value) {curve : selection.Carrier → Env base context}
    {dual : Env base (Core.dualCtx context)} (related : Relation.EnvRelated side context curve dual)
    (admits : Admissibility.Admissible side value pure (curve zero)) :
    Relation.Related side ty (fun step => value.eval base pure (curve step))
      ((Core.dualValue value).eval base (Core.dualValue_pure pure) dual) :=
  dual_phrase_related value pure curve dual related (Admissibility.OuterView.self related) admits

def lineJet :
    {ty : Ty} →
      ADEV.Requests.Directional.Euclidean ty →
      ty.denote base →
      ty.denote base →
      (Core.dualTy ty).denote base
  | _, .real, point, direction => (point, direction)
  | _, .product left right, point, direction =>
      (lineJet left point.1 direction.1, lineJet right point.2 direction.2)
  | _, .tensor _ element, point, direction =>
      fun index => lineJet element (point index) (direction index)

theorem line_slope (point direction : selection.Carrier) :
    HasDerivative (fun step => Probability.Analysis.Real.line point direction step) zero
      direction := by
  have slope := hasDerivative_add (hasDerivative_const point zero)
    (hasDerivative_smul direction (hasDerivative_identity zero))
  rw [mul_one, add_comm, add_zero] at slope
  exact slope

@[trust_claim] theorem line_related :
    {ty : Ty} →
      (euclidean : ADEV.Requests.Directional.Euclidean ty) →
      (point direction : ty.denote base) →
      Relation.Related side ty (euclidean.line point direction) (lineJet euclidean point direction)
  | _, .real, point, direction =>
      ⟨congrArg Subtype.val
          (ADEV.Requests.Directional.Euclidean.line_zero .real point direction),
        (line_slope point.val direction.val).atSide side⟩
  | _, .product left right, point, direction =>
      ⟨line_related left point.1 direction.1, line_related right point.2 direction.2⟩
  | _, .tensor _ element, point, direction =>
      fun index => line_related element (point index) (direction index)

end RePPL.Inference.ADEV.Dual
