module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Carrier.Base
public import RePPL.Inference.Exact.Inner.Normalize
public meta import RePPL.Ch.Syntax.Type.FoldStep
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Abstract positivity certification for promoted normalizations

A promoted normalization `.promote (Code.normalizeOk source)` is semantically
safe only when `source`'s total mass is strictly positive at every environment.
This module implements a sound abstract evaluator `evalAbs` over `Phrase` that
tracks exact values for discrete carriers, strict positivity and unit-interval
bounds for reals, and structural trees (with an unknown `top` element) for data
types.

`checkTotalPositive` evaluates `Runtime.totalCode ops code` in this abstract
domain—first at completely unknown inputs, and if needed splitting finite
parameters up to a bounded budget—certifying `∀ input, totalCode ... ≠ 0` by
kernel reduction. `rowsPromoteNormalizeOk` uses this certificate to supply an
`Emitted ops (.promote (Code.normalizeOk source))` instance automatically. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Inner.Positive

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier.Domain
open Probability.Real Probability.Real.Construction
open Probability (Tree Signature)

structure AbsReal where
  gtZero : Bool
  geOne : Bool
  ltOne : Bool
  leZero : Bool
  deriving DecidableEq, Repr

namespace AbsReal

def top : AbsReal := ⟨false, false, false, false⟩

def positive : AbsReal := ⟨true, false, false, false⟩

def ofRat (q : Rat) : AbsReal :=
  match q.num with
  | .ofNat 0 => ⟨false, false, true, true⟩
  | .ofNat (n + 1) =>
      let ge1 := decide (q.den ≤ n + 1)
      ⟨true, ge1, !ge1, false⟩
  | .negSucc _ => ⟨false, false, true, true⟩

def join (a b : AbsReal) : AbsReal :=
  ⟨a.gtZero && b.gtZero, a.geOne && b.geOne, a.ltOne && b.ltOne, a.leZero && b.leZero⟩

def ofDomain : Domain → AbsReal → AbsReal
  | .positive, a => { a with gtZero := true }
  | _, a => a

def domainNonneg : Domain → Bool
  | .nonneg | .positive | .unitInterval => true
  | .all | .nonzero | .aboveMinusOne => false

def add (d e : Domain) (a b : AbsReal) : AbsReal :=
  let aPos := a.gtZero || d == .positive
  let bPos := b.gtZero || e == .positive
  let aNonneg := domainNonneg d || aPos
  let bNonneg := domainNonneg e || bPos
  ⟨(aPos && bNonneg) || (aNonneg && bPos),
    (a.geOne && bNonneg) || (aNonneg && b.geOne),
    (a.ltOne && b.leZero) || (a.leZero && b.ltOne),
    a.leZero && b.leZero⟩

def mul (d e : Domain) (a b : AbsReal) : AbsReal :=
  let aPos := a.gtZero || d == .positive
  let bPos := b.gtZero || e == .positive
  let aNonneg := domainNonneg d || aPos
  let bNonneg := domainNonneg e || bPos
  ⟨aPos && bPos,
    a.geOne && b.geOne,
    false,
    (a.leZero && bNonneg) || (aNonneg && b.leZero)⟩

def div (d e : Domain) (a b : AbsReal) : AbsReal :=
  let aPos := a.gtZero || d == .positive
  let bPos := b.gtZero || e == .positive
  ⟨aPos && bPos, false, false, false⟩

def sub (a b : AbsReal) : AbsReal :=
  ⟨(a.geOne && b.ltOne) || (a.gtZero && b.leZero), false, false, false⟩

def clamp (a : AbsReal) : AbsReal :=
  ⟨a.gtZero, a.geOne, a.ltOne, false⟩

def sqrt (d : Domain) (a : AbsReal) : AbsReal :=
  ⟨a.gtZero || d == .positive, false, false, false⟩

def lt (a b : AbsReal) : Option Bool :=
  if (a.leZero && b.gtZero) || (a.ltOne && b.geOne) then some true
  else if (b.leZero && a.gtZero) || (b.ltOne && a.geOne) then some false
  else none

def Holds (a : AbsReal) (x : Dedekind.selection.Carrier) : Prop :=
  (a.gtZero = true → Dedekind.lt Dedekind.zero x) ∧
  (a.geOne = true → Dedekind.le Dedekind.one x) ∧
  (a.ltOne = true → Dedekind.lt x Dedekind.one) ∧
  (a.leZero = true → Dedekind.le x Dedekind.zero)

theorem holds_top (x : Dedekind.selection.Carrier) : top.Holds x :=
  ⟨nofun, nofun, nofun, nofun⟩

theorem holds_positive {x : Dedekind.selection.Carrier} (pos : Dedekind.lt Dedekind.zero x) :
    positive.Holds x :=
  ⟨fun _ => pos, nofun, nofun, nofun⟩

theorem holds_ofRat (q : Rat) : (ofRat q).Holds (Dedekind.selection.ofRat q) := by
  have hden : 0 < q.den := q.den_pos
  cases hnum : q.num with
  | ofNat m =>
      cases m with
      | zero =>
          simp only [ofRat, hnum, Holds]
          refine ⟨nofun, nofun, fun _ => ?_, fun _ => ?_⟩
          · rw [← Dedekind.ofRat_one]
            exact (Dedekind.ofRat_lt_iff _ _).mpr (by
              change q.blt 1 = true
              simp [Rat.blt, hnum])
          · rw [← Dedekind.ofRat_zero]
            exact (Dedekind.ofRat_le_iff _ _).mpr (Rat.not_lt.mp (by
              change ¬((0 : Rat).blt q = true)
              simp [Rat.blt, hnum]))
      | succ n =>
          simp only [ofRat, hnum, Holds]
          refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_, nofun⟩
          · rw [← Dedekind.ofRat_zero]
            exact (Dedekind.ofRat_lt_iff _ _).mpr (by
              change (0 : Rat).blt q = true
              simp [Rat.blt, hnum])
          · rw [← Dedekind.ofRat_one]
            have hle : q.den ≤ n + 1 := of_decide_eq_true h
            exact (Dedekind.ofRat_le_iff _ _).mpr (Rat.not_lt.mp (by
              change ¬(q.blt 1 = true)
              simp [Rat.blt, hnum]
              omega))
          · rw [← Dedekind.ofRat_one]
            have hlt : n + 1 < q.den := by
              have : decide (q.den ≤ n + 1) = false := by
                cases hc : decide (q.den ≤ n + 1) <;> simp [hc] at h ⊢
              exact Nat.lt_of_not_le (of_decide_eq_false this)
            exact (Dedekind.ofRat_lt_iff _ _).mpr (by
              change q.blt 1 = true
              simp [Rat.blt, hnum]
              omega)
  | negSucc k =>
      simp only [ofRat, hnum, Holds]
      refine ⟨nofun, nofun, fun _ => ?_, fun _ => ?_⟩
      · rw [← Dedekind.ofRat_one]
        exact (Dedekind.ofRat_lt_iff _ _).mpr (by
          change q.blt 1 = true
          simp [Rat.blt, hnum])
      · rw [← Dedekind.ofRat_zero]
        exact (Dedekind.ofRat_le_iff _ _).mpr (Rat.not_lt.mp (by
          change ¬((0 : Rat).blt q = true)
          simp [Rat.blt, hnum]))

theorem holds_join_left {a b : AbsReal} {x : Dedekind.selection.Carrier} (h : a.Holds x) :
    (a.join b).Holds x :=
  ⟨fun p => h.1 (Bool.and_eq_true_iff.mp p).1,
   fun p => h.2.1 (Bool.and_eq_true_iff.mp p).1,
   fun p => h.2.2.1 (Bool.and_eq_true_iff.mp p).1,
   fun p => h.2.2.2 (Bool.and_eq_true_iff.mp p).1⟩

theorem holds_join_right {a b : AbsReal} {x : Dedekind.selection.Carrier} (h : b.Holds x) :
    (a.join b).Holds x :=
  ⟨fun p => h.1 (Bool.and_eq_true_iff.mp p).2,
   fun p => h.2.1 (Bool.and_eq_true_iff.mp p).2,
   fun p => h.2.2.1 (Bool.and_eq_true_iff.mp p).2,
   fun p => h.2.2.2 (Bool.and_eq_true_iff.mp p).2⟩

theorem holds_ofDomain {d : Domain} {a : AbsReal} {x : base.Refined d} (h : a.Holds x.val) :
    (ofDomain d a).Holds x.val := by
  cases d <;> try exact h
  exact ⟨fun _ => x.property, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem domain_pos {d : Domain} {a : AbsReal} {x : base.Refined d} (h : a.Holds x.val)
    (pos : (a.gtZero || d == .positive) = true) : Dedekind.lt Dedekind.zero x.val := by
  rcases Bool.or_eq_true_iff.mp pos with g | eqp
  · exact h.1 g
  · cases d <;> simp only [beq_iff_eq, reduceCtorEq] at eqp
    exact x.property

private theorem domain_nonneg {d : Domain} {a : AbsReal} {x : base.Refined d} (h : a.Holds x.val)
    (nn : (domainNonneg d || (a.gtZero || d == .positive)) = true) :
    Dedekind.le Dedekind.zero x.val := by
  rcases Bool.or_eq_true_iff.mp nn with dn | dp
  · cases d <;> simp only [domainNonneg, Bool.false_eq_true] at dn
    · exact x.property
    · exact Dedekind.le_of_lt x.property
    · exact x.property.1
  · exact Dedekind.le_of_lt (domain_pos h dp)

theorem holds_add {d e : Domain} {a b : AbsReal} {x : base.Refined d} {y : base.Refined e}
    (ha : a.Holds x.val) (hb : b.Holds y.val) :
    (add d e a b).Holds (Dedekind.add x.val y.val) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · obtain ⟨hp, hnn⟩ := Bool.and_eq_true_iff.mp h1
      have sum := Dedekind.add_lt_add_le (domain_pos ha hp) (domain_nonneg hb hnn)
      rwa [Dedekind.add_zero] at sum
    · obtain ⟨hnn, hp⟩ := Bool.and_eq_true_iff.mp h2
      have sum := Dedekind.add_lt_add_le (domain_pos hb hp) (domain_nonneg ha hnn)
      rw [Dedekind.add_zero, Dedekind.add_comm] at sum
      exact sum
  · rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · obtain ⟨h1, hnn⟩ := Bool.and_eq_true_iff.mp h1
      have sum := Dedekind.add_le_add (ha.2.1 h1) (domain_nonneg hb hnn)
      rwa [Dedekind.add_zero] at sum
    · obtain ⟨hnn, h1⟩ := Bool.and_eq_true_iff.mp h2
      have sum := Dedekind.add_le_add (domain_nonneg ha hnn) (hb.2.1 h1)
      rwa [Dedekind.zero_add] at sum
  · rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · obtain ⟨hl, hz⟩ := Bool.and_eq_true_iff.mp h1
      have sum := Dedekind.add_lt_add_le (ha.2.2.1 hl) (hb.2.2.2 hz)
      rwa [Dedekind.add_zero] at sum
    · obtain ⟨hz, hl⟩ := Bool.and_eq_true_iff.mp h2
      have sum := Dedekind.add_lt_add_le (hb.2.2.1 hl) (ha.2.2.2 hz)
      rw [Dedekind.add_zero, Dedekind.add_comm] at sum
      exact sum
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have sum := Dedekind.add_le_add (ha.2.2.2 h1) (hb.2.2.2 h2)
    rwa [Dedekind.add_zero] at sum

theorem holds_mul {d e : Domain} {a b : AbsReal} {x : base.Refined d} {y : base.Refined e}
    (ha : a.Holds x.val) (hb : b.Holds y.val) :
    (mul d e a b).Holds (Dedekind.mul x.val y.val) := by
  refine ⟨fun h => ?_, fun h => ?_, nofun, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact Dedekind.mul_positive (domain_pos ha h1) (domain_pos hb h2)
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hx := ha.2.1 h1
    have hy := hb.2.1 h2
    have xnn := Dedekind.le_trans (Dedekind.le_of_lt Dedekind.one_positive) hx
    have step1 := Dedekind.mul_le_mul_nonnegative_left hy xnn
    rw [Dedekind.mul_one] at step1
    exact Dedekind.le_trans hx step1
  · rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · obtain ⟨hz, hnn⟩ := Bool.and_eq_true_iff.mp h1
      have step := Dedekind.mul_le_mul_nonnegative_right (ha.2.2.2 hz) (domain_nonneg hb hnn)
      rwa [Dedekind.zero_mul] at step
    · obtain ⟨hnn, hz⟩ := Bool.and_eq_true_iff.mp h2
      have step := Dedekind.mul_le_mul_nonnegative_left (hb.2.2.2 hz) (domain_nonneg ha hnn)
      rwa [Dedekind.mul_zero] at step

theorem holds_div {d e : Domain} {a b : AbsReal} {x : base.Refined d} {y : base.Refined e}
    (ha : a.Holds x.val) (hb : b.Holds y.val) :
    (div d e a b).Holds (Dedekind.div x.val y.val) := by
  refine ⟨fun h => ?_, nofun, nofun, nofun⟩
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact Dedekind.div_positive (domain_pos ha h1) (domain_pos hb h2)

theorem holds_sub {a b : AbsReal} {x y : Dedekind.selection.Carrier}
    (ha : a.Holds x) (hb : b.Holds y) :
    (sub a b).Holds (Dedekind.sub x y) := by
  refine ⟨fun h => ?_, nofun, nofun, nofun⟩
  rw [Dedekind.sub_positive_iff]
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · obtain ⟨hge, hlt⟩ := Bool.and_eq_true_iff.mp h1
    exact Dedekind.lt_of_lt_of_le (hb.2.2.1 hlt) (ha.2.1 hge)
  · obtain ⟨hgt, hle⟩ := Bool.and_eq_true_iff.mp h2
    exact Dedekind.lt_of_le_of_lt (hb.2.2.2 hle) (ha.1 hgt)

theorem holds_clamp {a : AbsReal} {x : Dedekind.selection.Carrier} (ha : a.Holds x) :
    (clamp a).Holds (base.clamp x) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, nofun⟩
  · have pos := ha.1 h
    change Dedekind.lt Dedekind.zero (NNReal.toReal (NNReal.ofReal x))
    rwa [NNReal.toReal_ofReal (Dedekind.le_of_lt pos)]
  · have ge1 := ha.2.1 h
    have nn := Dedekind.le_trans (Dedekind.le_of_lt Dedekind.one_positive) ge1
    change Dedekind.le Dedekind.one (NNReal.toReal (NNReal.ofReal x))
    rwa [NNReal.toReal_ofReal nn]
  · have lt1 := ha.2.2.1 h
    change Dedekind.lt (NNReal.toReal (NNReal.ofReal x)) Dedekind.one
    by_cases nn : Dedekind.le Dedekind.zero x
    · rwa [NNReal.toReal_ofReal nn]
    · rw [NNReal.ofReal_of_not_nonnegative nn, NNReal.toReal_zero]
      exact Dedekind.one_positive

theorem holds_sqrt {d : Domain} {a : AbsReal} {x : base.Refined d} (ha : a.Holds x.val) :
    (sqrt d a).Holds (Domain.realSqrt x.val) := by
  refine ⟨fun h => ?_, nofun, nofun, nofun⟩
  have pos := domain_pos ha h
  have embedded : NNReal.lt NNReal.zero (NNReal.ofReal x.val) := by
    change Dedekind.lt Dedekind.zero (NNReal.toReal (NNReal.ofReal x.val))
    rwa [NNReal.toReal_ofReal (Dedekind.le_of_lt pos)]
  exact Probability.Analysis.sqrt_positive _ embedded

theorem lt_sound {a b : AbsReal} {x y : Dedekind.selection.Carrier}
    (ha : a.Holds x) (hb : b.Holds y) {result : Bool} (eq : lt a b = some result) :
    base.lt x y = result := by
  unfold lt at eq
  split at eq
  next htrue =>
    cases eq
    have hlt : Dedekind.lt x y := by
      rcases Bool.or_eq_true_iff.mp htrue with h1 | h2
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h1
        exact Dedekind.lt_of_le_of_lt (ha.2.2.2 hl) (hb.1 hr)
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h2
        exact Dedekind.lt_of_lt_of_le (ha.2.2.1 hl) (hb.2.1 hr)
    exact @decide_eq_true (Dedekind.lt x y) (Classical.propDecidable _) hlt
  next =>
    split at eq
    next hfalse =>
      cases eq
      have hgt : Dedekind.lt y x := by
        rcases Bool.or_eq_true_iff.mp hfalse with h1 | h2
        · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h1
          exact Dedekind.lt_of_le_of_lt (hb.2.2.2 hl) (ha.1 hr)
        · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h2
          exact Dedekind.lt_of_lt_of_le (hb.2.2.1 hl) (ha.2.1 hr)
      exact @decide_eq_false (Dedekind.lt x y) (Classical.propDecidable _)
        (fun hlt => Dedekind.lt_irrefl _ (Dedekind.lt_trans hlt hgt))
    next => cases eq

end AbsReal

inductive AbsSum (α β : Type) where
  | top
  | inl (a : α)
  | inr (b : β)

inductive AbsTree {Sorts : Type} (signature : Signature Sorts)
    (Field : (sort : Sorts) → signature.Ctor sort → Type) : Sorts → Type where
  | top {sort : Sorts} : AbsTree signature Field sort
  | node {sort : Sorts} (ctor : signature.Ctor sort) (field : Field sort ctor)
      (children : (index : Fin (signature.arity sort ctor)) →
        AbsTree signature Field (signature.childSort sort ctor index)) :
      AbsTree signature Field sort

namespace AbsTree

inductive Lift {Sorts : Type} {signature : Signature Sorts}
    {Field : (sort : Sorts) → signature.Ctor sort → Type}
    {Image : (sort : Sorts) → signature.Ctor sort → Type}
    (R : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop) :
    {sort : Sorts} → AbsTree signature Field sort → Tree signature Image sort → Prop where
  | top {sort : Sorts} (tree : Tree signature Image sort) : Lift R .top tree
  | node {sort : Sorts} (ctor : signature.Ctor sort)
      {field : Field sort ctor} {image : Image sort ctor}
      {children : (index : Fin (signature.arity sort ctor)) →
        AbsTree signature Field (signature.childSort sort ctor index)}
      {imageChildren : (index : Fin (signature.arity sort ctor)) →
        Tree signature Image (signature.childSort sort ctor index)}
      (fieldRel : R sort ctor field image)
      (childrenRel : ∀ index, Lift R (children index) (imageChildren index)) :
      Lift R (.node ctor field children) (.node ctor image imageChildren)

def join {Sorts : Type} {signature : Signature Sorts}
    {Field : (sort : Sorts) → signature.Ctor sort → Type}
    (decCtor : ∀ sort, DecidableEq (signature.Ctor sort))
    (joinField : ∀ sort ctor, Field sort ctor → Field sort ctor → Field sort ctor) :
    {sort : Sorts} → AbsTree signature Field sort → AbsTree signature Field sort →
      AbsTree signature Field sort
  | sort, .node ctor1 f1 k1, .node ctor2 f2 k2 =>
      match decCtor sort ctor1 ctor2 with
      | isTrue h =>
          match ctor2, h, f2, k2 with
          | _, rfl, f2, k2 =>
              .node ctor1 (joinField _ ctor1 f1 f2)
                (fun i => join decCtor joinField (k1 i) (k2 i))
      | isFalse _ => .top
  | _, _, _ => .top

theorem lift_join_left {Sorts : Type} {signature : Signature Sorts}
    {Field : (sort : Sorts) → signature.Ctor sort → Type}
    {Image : (sort : Sorts) → signature.Ctor sort → Type}
    (decCtor : ∀ sort, DecidableEq (signature.Ctor sort))
    {R : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop}
    {joinField : ∀ sort ctor, Field sort ctor → Field sort ctor → Field sort ctor}
    (hField : ∀ sort ctor f1 f2 img, R sort ctor f1 img → R sort ctor (joinField sort ctor f1 f2) img)
    {sort : Sorts} {a b : AbsTree signature Field sort} {t : Tree signature Image sort}
    (ha : Lift R a t) : Lift R (join decCtor joinField a b) t := by
  induction ha with
  | top tree => cases b <;> exact .top tree
  | node ctor fieldRel childrenRel ih =>
      cases b with
      | top => exact .top _
      | node ctor2 f2 k2 =>
          simp only [join]
          cases decCtor _ ctor ctor2 with
          | isTrue same =>
              subst same
              exact .node ctor (hField _ ctor _ _ _ fieldRel) (fun i => ih i)
          | isFalse _ => exact .top _

theorem lift_join_right {Sorts : Type} {signature : Signature Sorts}
    {Field : (sort : Sorts) → signature.Ctor sort → Type}
    {Image : (sort : Sorts) → signature.Ctor sort → Type}
    (decCtor : ∀ sort, DecidableEq (signature.Ctor sort))
    {R : ∀ sort ctor, Field sort ctor → Image sort ctor → Prop}
    {joinField : ∀ sort ctor, Field sort ctor → Field sort ctor → Field sort ctor}
    (hField : ∀ sort ctor f1 f2 img, R sort ctor f2 img → R sort ctor (joinField sort ctor f1 f2) img)
    {sort : Sorts} {a b : AbsTree signature Field sort} {t : Tree signature Image sort}
    (hb : Lift R b t) : Lift R (join decCtor joinField a b) t := by
  induction hb with
  | top tree => cases a <;> exact .top tree
  | node ctor fieldRel childrenRel ih =>
      cases a with
      | top => exact .top _
      | node ctor1 f1 k1 =>
          simp only [join]
          cases decCtor _ ctor1 ctor with
          | isTrue same =>
              subst same
              exact .node ctor1 (hField _ ctor1 _ _ _ fieldRel) (fun i => ih i)
          | isFalse _ => exact .top _

noncomputable def fold {Sorts : Type} {signature : Signature Sorts}
    {Field : (sort : Sorts) → signature.Ctor sort → Type}
    {Result : Sorts → Type}
    (topResult : ∀ sort, Result sort)
    (algebra : ∀ sort, Tree.Layer signature Field Result sort → Result sort)
    {sort : Sorts} (tree : AbsTree signature Field sort) : Result sort :=
  AbsTree.rec (motive := fun sort _ => Result sort)
    (top := fun {sort} => topResult sort)
    (node := fun {sort} ctor field _ ih => algebra sort ⟨ctor, field, ih⟩)
    tree

end AbsTree

def absAlgebra :
    Ch.Syntax.Type.Fold.TyFold.Algebra (fun _ => Type) (fun _ => Nat → Nat → Type) (fun _ => Nat → Type) where
  unit := Unit
  bool := Option Bool
  atom := Option String
  nat := Option Nat
  real := fun _ => AbsReal
  index := fun shape => Option (Shape.Index shape)
  product := fun _ _ left right => left × right
  sum := fun _ _ left right => AbsSum left right
  arrow := fun _ _ argument result => argument → result
  tensor := fun shape _ element => Shape.Index shape → element
  thunk := fun _ _ _ => Unit
  data := fun children _ sort carrier =>
    AbsTree (Children.signature children) (fun sort ctor => carrier sort ctor.val) sort
  fieldsNil := fun _ _ => Unit
  fieldsCons := fun _ _ head tail sort ctor =>
    match sort with
    | 0 => head ctor
    | sort + 1 => tail sort ctor
  listNil := fun _ => Unit
  listCons := fun _ _ field tail ctor =>
    match ctor with
    | 0 => field
    | ctor + 1 => tail ctor

@[implicit_reducible] def Abs (ty : Ty) : Type :=
  Ch.Syntax.Type.Fold.TyFold.walk absAlgebra ty

@[implicit_reducible] def AbsFields {children : Children} (fields : Fields children) (sort ctor : Nat) :
    Type :=
  Ch.Syntax.Type.Fold.TyFold.walkFields absAlgebra fields sort ctor

@[implicit_reducible] def AbsFieldList {ctors : List (List Nat)} (fields : FieldList ctors)
    (ctor : Nat) : Type :=
  Ch.Syntax.Type.Fold.TyFold.walkList absAlgebra fields ctor

run_meta Ch.Syntax.Type.FoldStep.addTyFoldUnfolding ``Abs ``AbsFields ``AbsFieldList `RePPL.Ch.Syntax.Type.Fold.TyFold

def joinOpt {α : Type} [DecidableEq α] : Option α → Option α → Option α
  | some x, some y => if x = y then some x else none
  | _, _ => none

theorem rel_joinOpt_left {α : Type} [DecidableEq α] {a b : Option α} {v : α}
    (ha : ∀ x, a = some x → v = x) : ∀ x, joinOpt a b = some x → v = x := by
  cases a with
  | none => intro _ hx; cases hx
  | some u =>
      cases b with
      | none => intro _ hx; cases hx
      | some w =>
          intro x hx
          by_cases h : u = w
          · simp only [joinOpt, h, ↓reduceIte, Option.some.injEq] at hx
            exact hx ▸ h ▸ ha u rfl
          · simp only [joinOpt, h, ↓reduceIte] at hx
            cases hx

theorem rel_joinOpt_right {α : Type} [DecidableEq α] {a b : Option α} {v : α}
    (hb : ∀ y, b = some y → v = y) : ∀ x, joinOpt a b = some x → v = x := by
  cases a with
  | none => intro _ hx; cases hx
  | some u =>
      cases b with
      | none => intro _ hx; cases hx
      | some w =>
          intro x hx
          by_cases h : u = w
          · simp only [joinOpt, h, ↓reduceIte, Option.some.injEq] at hx
            exact hx ▸ h ▸ hb w rfl
          · simp only [joinOpt, h, ↓reduceIte] at hx
            cases hx

theorem rel_optBin {α β γ : Type} (f : α → β → γ)
    {a : Option α} {b : Option β} {u : α} {v : β}
    (ha : ∀ x, a = some x → u = x) (hb : ∀ y, b = some y → v = y) :
    ∀ r, (Option.bind a fun m => Option.map (f m) b) = some r → f u v = r := by
  cases a with
  | none => intro _ h; cases h
  | some m =>
      cases b with
      | none => intro _ h; cases h
      | some n =>
          intro r h
          cases h
          rw [ha m rfl, hb n rfl]

def childrenCtorDecEq (children : Children) (sort : Nat) :
    DecidableEq ((Children.signature children).Ctor sort) :=
  inferInstanceAs (DecidableEq (Fin (Children.ctors children sort).length))

def Abs.top : (ty : Ty) → Abs ty
  | .unit => ()
  | .bool => none
  | .atom => none
  | .nat => none
  | .real d => AbsReal.ofDomain d AbsReal.top
  | .index _ => none
  | .product left right => (Abs.top left, Abs.top right)
  | .sum _ _ => AbsSum.top
  | .arrow _ result => fun _ => Abs.top result
  | .tensor _ element => fun _ => Abs.top element
  | .thunk _ _ => ()
  | .data _ _ _ => AbsTree.top

mutual

def Abs.join : (ty : Ty) → Abs ty → Abs ty → Abs ty
  | .unit, _, _ => ()
  | .bool, a, b => joinOpt a b
  | .atom, a, b => joinOpt a b
  | .nat, a, b => joinOpt a b
  | .real _, a, b => AbsReal.join a b
  | .index shape, a, b => @joinOpt _ (Shape.decideEq shape) a b
  | .product left right, a, b => (Abs.join left a.1 b.1, Abs.join right a.2 b.2)
  | .sum left right, a, b =>
      match a, b with
      | .inl x, .inl y => .inl (Abs.join left x y)
      | .inr x, .inr y => .inr (Abs.join right x y)
      | _, _ => AbsSum.top
  | .arrow _ result, f, g => fun x => Abs.join result (f x) (g x)
  | .tensor _ element, f, g => fun i => Abs.join element (f i) (g i)
  | .thunk _ _, _, _ => ()
  | .data children fields _, a, b =>
      AbsTree.join (childrenCtorDecEq children)
        (fun sort ctor => Abs.joinFields fields sort ctor.val) a b

def Abs.joinFields : {children : Children} → (fields : Fields children) → (sort ctor : Nat) →
    AbsFields fields sort ctor → AbsFields fields sort ctor → AbsFields fields sort ctor
  | _, .nil, _, _, _, _ => ()
  | _, .cons head _, 0, ctor, a, b => Abs.joinFieldList head ctor a b
  | _, .cons _ tail, sort + 1, ctor, a, b => Abs.joinFields tail sort ctor a b

def Abs.joinFieldList : {ctors : List (List Nat)} → (list : FieldList ctors) → (ctor : Nat) →
    AbsFieldList list ctor → AbsFieldList list ctor → AbsFieldList list ctor
  | _, .nil, _, _, _ => ()
  | _, .cons field _, 0, a, b => Abs.join field a b
  | _, .cons _ tail, ctor + 1, a, b => Abs.joinFieldList tail ctor a b

end

mutual

def Abs.Rel : (ty : Ty) → Abs ty → ty.denote base → Prop
  | .unit, _, _ => True
  | .bool, a, v => ∀ b, a = some b → v = b
  | .atom, a, v => ∀ s, a = some s → v = s
  | .nat, a, v => ∀ n, a = some n → v = n
  | .real _, a, v => a.Holds v.val
  | .index _, a, v => ∀ i, a = some i → v = i
  | .product left right, a, v => Abs.Rel left a.1 v.1 ∧ Abs.Rel right a.2 v.2
  | .sum left right, a, v =>
      match a, v with
      | AbsSum.top, _ => True
      | .inl x, .inl u => Abs.Rel left x u
      | .inr y, .inr u => Abs.Rel right y u
      | _, _ => False
  | .arrow argument result, f, g => ∀ a v, Abs.Rel argument a v → Abs.Rel result (f a) (g v)
  | .tensor _ element, f, g => ∀ i, Abs.Rel element (f i) (g i)
  | .thunk _ _, _, _ => True
  | .data children fields _, a, v =>
      AbsTree.Lift (signature := Children.signature children)
        (fun sort ctor => Abs.RelFields fields sort ctor.val) a v

def Abs.RelFields : {children : Children} → (fields : Fields children) → (sort ctor : Nat) →
    AbsFields fields sort ctor → fields.fieldDenote base sort ctor → Prop
  | _, .nil, _, _, _, _ => True
  | _, .cons head _, 0, ctor, a, v => Abs.RelFieldList head ctor a v
  | _, .cons _ tail, sort + 1, ctor, a, v => Abs.RelFields tail sort ctor a v

def Abs.RelFieldList : {ctors : List (List Nat)} → (list : FieldList ctors) → (ctor : Nat) →
    AbsFieldList list ctor → list.fieldDenote base ctor → Prop
  | _, .nil, _, _, _ => True
  | _, .cons field _, 0, a, v => Abs.Rel field a v
  | _, .cons _ tail, ctor + 1, a, v => Abs.RelFieldList tail ctor a v

end

theorem Abs.rel_top : (ty : Ty) → (v : ty.denote base) → Abs.Rel ty (Abs.top ty) v
  | .unit, _ => trivial
  | .bool, _ => fun _ h => nomatch h
  | .atom, _ => fun _ h => nomatch h
  | .nat, _ => fun _ h => nomatch h
  | .real _, v => AbsReal.holds_ofDomain (x := v) (AbsReal.holds_top v.val)
  | .index _, _ => fun _ h => nomatch h
  | .product left right, v => ⟨Abs.rel_top left v.1, Abs.rel_top right v.2⟩
  | .sum _ _, _ => trivial
  | .arrow _ result, g => fun _ v _ => Abs.rel_top result (g v)
  | .tensor _ element, g => fun i => Abs.rel_top element (g i)
  | .thunk _ _, _ => trivial
  | .data _ _ _, v => .top v

mutual

theorem Abs.rel_join_left : (ty : Ty) → {a b : Abs ty} → {v : ty.denote base} →
    Abs.Rel ty a v → Abs.Rel ty (Abs.join ty a b) v
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, h => rel_joinOpt_left h
  | .atom, _, _, _, h => rel_joinOpt_left h
  | .nat, _, _, _, h => rel_joinOpt_left h
  | .real _, _, _, _, h => AbsReal.holds_join_left h
  | .index _, _, _, _, h => rel_joinOpt_left h
  | .product left right, _, _, _, ⟨h1, h2⟩ =>
      ⟨Abs.rel_join_left left h1, Abs.rel_join_left right h2⟩
  | .sum left right, a, b, v, h => by
      cases a with
      | top => cases b <;> exact trivial
      | inl x =>
          cases b with
          | inl y =>
              cases v with
              | inl u => exact Abs.rel_join_left left h
              | inr _ => exact h.elim
          | _ => exact trivial
      | inr x =>
          cases b with
          | inr y =>
              cases v with
              | inr u => exact Abs.rel_join_left right h
              | inl _ => exact h.elim
          | _ => exact trivial
  | .arrow _ result, _, _, _, h => fun x u hu => Abs.rel_join_left result (h x u hu)
  | .tensor _ element, _, _, _, h => fun i => Abs.rel_join_left element (h i)
  | .thunk _ _, _, _, _, _ => trivial
  | .data children fields _, _, _, _, h =>
      AbsTree.lift_join_left (childrenCtorDecEq children)
        (fun sort ctor _ _ _ hf => Abs.rel_joinFields_left fields sort ctor.val hf) h

theorem Abs.rel_joinFields_left : {children : Children} → (fields : Fields children) →
    (sort ctor : Nat) → {a b : AbsFields fields sort ctor} → {v : fields.fieldDenote base sort ctor} →
    Abs.RelFields fields sort ctor a v → Abs.RelFields fields sort ctor (Abs.joinFields fields sort ctor a b) v
  | _, .nil, _, _, _, _, _, _ => trivial
  | _, .cons head _, 0, ctor, _, _, _, h => Abs.rel_joinFieldList_left head ctor h
  | _, .cons _ tail, sort + 1, ctor, _, _, _, h => Abs.rel_joinFields_left tail sort ctor h

theorem Abs.rel_joinFieldList_left : {ctors : List (List Nat)} → (list : FieldList ctors) →
    (ctor : Nat) → {a b : AbsFieldList list ctor} → {v : list.fieldDenote base ctor} →
    Abs.RelFieldList list ctor a v → Abs.RelFieldList list ctor (Abs.joinFieldList list ctor a b) v
  | _, .nil, _, _, _, _, _ => trivial
  | _, .cons field _, 0, _, _, _, h => Abs.rel_join_left field h
  | _, .cons _ tail, ctor + 1, _, _, _, h => Abs.rel_joinFieldList_left tail ctor h

end

mutual

theorem Abs.rel_join_right : (ty : Ty) → {a b : Abs ty} → {v : ty.denote base} →
    Abs.Rel ty b v → Abs.Rel ty (Abs.join ty a b) v
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, h => rel_joinOpt_right h
  | .atom, _, _, _, h => rel_joinOpt_right h
  | .nat, _, _, _, h => rel_joinOpt_right h
  | .real _, _, _, _, h => AbsReal.holds_join_right h
  | .index _, _, _, _, h => rel_joinOpt_right h
  | .product left right, _, _, _, ⟨h1, h2⟩ =>
      ⟨Abs.rel_join_right left h1, Abs.rel_join_right right h2⟩
  | .sum left right, a, b, v, h => by
      cases b with
      | top => cases a <;> exact trivial
      | inl y =>
          cases a with
          | inl x =>
              cases v with
              | inl u => exact Abs.rel_join_right left h
              | inr _ => exact h.elim
          | _ => exact trivial
      | inr y =>
          cases a with
          | inr x =>
              cases v with
              | inr u => exact Abs.rel_join_right right h
              | inl _ => exact h.elim
          | _ => exact trivial
  | .arrow _ result, _, _, _, h => fun x u hu => Abs.rel_join_right result (h x u hu)
  | .tensor _ element, _, _, _, h => fun i => Abs.rel_join_right element (h i)
  | .thunk _ _, _, _, _, _ => trivial
  | .data children fields _, _, _, _, h =>
      AbsTree.lift_join_right (childrenCtorDecEq children)
        (fun sort ctor _ _ _ hf => Abs.rel_joinFields_right fields sort ctor.val hf) h

theorem Abs.rel_joinFields_right : {children : Children} → (fields : Fields children) →
    (sort ctor : Nat) → {a b : AbsFields fields sort ctor} → {v : fields.fieldDenote base sort ctor} →
    Abs.RelFields fields sort ctor b v → Abs.RelFields fields sort ctor (Abs.joinFields fields sort ctor a b) v
  | _, .nil, _, _, _, _, _, _ => trivial
  | _, .cons head _, 0, ctor, _, _, _, h => Abs.rel_joinFieldList_right head ctor h
  | _, .cons _ tail, sort + 1, ctor, _, _, _, h => Abs.rel_joinFields_right tail sort ctor h

theorem Abs.rel_joinFieldList_right : {ctors : List (List Nat)} → (list : FieldList ctors) →
    (ctor : Nat) → {a b : AbsFieldList list ctor} → {v : list.fieldDenote base ctor} →
    Abs.RelFieldList list ctor b v → Abs.RelFieldList list ctor (Abs.joinFieldList list ctor a b) v
  | _, .nil, _, _, _, _, _ => trivial
  | _, .cons field _, 0, _, _, _, h => Abs.rel_join_right field h
  | _, .cons _ tail, ctor + 1, _, _, _, h => Abs.rel_joinFieldList_right tail ctor h

end

def AbsEnv : Ctx → Type
  | [] => Unit
  | ty :: rest => Abs ty × AbsEnv rest

def AbsEnv.top : (context : Ctx) → AbsEnv context
  | [] => ()
  | ty :: rest => (Abs.top ty, AbsEnv.top rest)

def EnvRel : (context : Ctx) → AbsEnv context → Env base context → Prop
  | [], _, _ => True
  | ty :: rest, a, v => Abs.Rel ty a.1 v.1 ∧ EnvRel rest a.2 v.2

theorem envRel_top : (context : Ctx) → (v : Env base context) → EnvRel context (AbsEnv.top context) v
  | [], _ => trivial
  | ty :: rest, v => ⟨Abs.rel_top ty v.1, envRel_top rest v.2⟩

noncomputable def getAbs {context : Ctx} {ty : Ty} (v : Var context ty) : AbsEnv context → Abs ty :=
  Var.rec (motive := fun context ty _ => AbsEnv context → Abs ty)
    (head := fun env => env.1)
    (tail := fun _ ih env => ih env.2)
    v

theorem getAbs_rel : {context : Ctx} → {ty : Ty} → (v : Var context ty) →
    {a : AbsEnv context} → {e : Env base context} → EnvRel context a e →
    Abs.Rel ty (getAbs v a) (v.get base e)
  | _ :: _, _, .head, _, _, h => h.1
  | _ :: _, _, .tail v, _, _, h => getAbs_rel v h.2

def AbsArgs : List Ty → Type
  | [] => Unit
  | ty :: rest => Abs ty × AbsArgs rest

def ArgsRel : (types : List Ty) → AbsArgs types → Args.Denote base types → Prop
  | [], _, _ => True
  | ty :: rest, a, v => Abs.Rel ty a.1 v.1 ∧ ArgsRel rest a.2 v.2

def AbsJDen (context : Ctx) : Judgment → Type
  | .val ty => AbsEnv context → Abs ty
  | .args types => AbsEnv context → AbsArgs types
  | .code _ _ => PUnit

def JRel (context : Ctx) : (j : Judgment) → AbsJDen context j → JDen base context j → Prop
  | .val ty, a, v =>
      ∀ absEnv realEnv, EnvRel context absEnv realEnv → Abs.Rel ty (a absEnv) (v realEnv)
  | .args types, a, v =>
      ∀ absEnv realEnv, EnvRel context absEnv realEnv → ArgsRel types (a absEnv) (v realEnv)
  | .code _ _, _, _ => True

section DataLayer

def absChildrenAt (child : Nat → Ty) :
    (head : Nat) → (rest : List Nat) →
    Abs (Ty.children child head rest) →
    (index : Fin (head :: rest).length) → Abs (child ((head :: rest).get index))
  | _, [], value, ⟨0, _⟩ => value
  | _, [], _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, value, ⟨0, _⟩ => value.1
  | _, next :: rest, value, ⟨position + 1, bound⟩ =>
      absChildrenAt child next rest value.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩

theorem absChildrenAt_rel (child : Nat → Ty) :
    (head : Nat) → (rest : List Nat) →
    {a : Abs (Ty.children child head rest)} → {v : (Ty.children child head rest).denote base} →
    Abs.Rel (Ty.children child head rest) a v →
    (index : Fin (head :: rest).length) →
    Abs.Rel (child ((head :: rest).get index)) (absChildrenAt child head rest a index)
      (Ty.childrenAt base child head rest v index)
  | _, [], _, _, h, ⟨0, _⟩ => h
  | _, [], _, _, _, ⟨_ + 1, bound⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _, _ :: _, _, _, h, ⟨0, _⟩ => h.1
  | _, next :: rest, _, _, h, ⟨position + 1, bound⟩ =>
      absChildrenAt_rel child next rest h.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩

def absChildrenOf (child : Nat → Ty) :
    (head : Nat) → (rest : List Nat) →
    ((index : Fin (head :: rest).length) → Abs (child ((head :: rest).get index))) →
    Abs (Ty.children child head rest)
  | _, [], values => values ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, values =>
      (values ⟨0, Nat.succ_pos _⟩,
        absChildrenOf child next rest fun index =>
          values ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)

theorem absChildrenOf_rel (child : Nat → Ty) :
    (head : Nat) → (rest : List Nat) →
    {a : (index : Fin (head :: rest).length) → Abs (child ((head :: rest).get index))} →
    {v : (index : Fin (head :: rest).length) → (child ((head :: rest).get index)).denote base} →
    (∀ index, Abs.Rel (child ((head :: rest).get index)) (a index) (v index)) →
    Abs.Rel (Ty.children child head rest) (absChildrenOf child head rest a)
      (Ty.childrenOf base child head rest v)
  | _, [], _, _, h => h ⟨0, Nat.succ_pos _⟩
  | _, next :: rest, _, _, h =>
      ⟨h ⟨0, Nat.succ_pos _⟩,
        absChildrenOf_rel child next rest fun index => h ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩⟩

def absOpenPart (child : Nat → Ty) :
    (kids : List Nat) → (field : Ty) → Abs (Ty.part child kids field) →
    Abs field × ((index : Fin kids.length) → Abs (child (kids.get index)))
  | [], _, value => (value, fun index => index.elim0)
  | head :: rest, _, value => (value.1, absChildrenAt child head rest value.2)

theorem absOpenPart_rel (child : Nat → Ty) :
    (kids : List Nat) → (field : Ty) →
    {a : Abs (Ty.part child kids field)} → {v : (Ty.part child kids field).denote base} →
    Abs.Rel (Ty.part child kids field) a v →
    Abs.Rel field (absOpenPart child kids field a).1 (Ty.openPart base child kids field v).1 ∧
      ∀ index, Abs.Rel (child (kids.get index)) ((absOpenPart child kids field a).2 index)
        ((Ty.openPart base child kids field v).2 index)
  | [], _, _, _, h => ⟨h, fun index => index.elim0⟩
  | head :: rest, _, _, _, h => ⟨h.1, fun index => absChildrenAt_rel child head rest h.2 index⟩

def absClosePart (child : Nat → Ty) :
    (kids : List Nat) → (field : Ty) →
    Abs field × ((index : Fin kids.length) → Abs (child (kids.get index))) →
    Abs (Ty.part child kids field)
  | [], _, opened => opened.1
  | head :: rest, _, opened => (opened.1, absChildrenOf child head rest opened.2)

theorem absClosePart_rel (child : Nat → Ty) :
    (kids : List Nat) → (field : Ty) →
    {a : Abs field × ((index : Fin kids.length) → Abs (child (kids.get index)))} →
    {v : field.denote base × ((index : Fin kids.length) → (child (kids.get index)).denote base)} →
    Abs.Rel field a.1 v.1 →
    (∀ index, Abs.Rel (child (kids.get index)) (a.2 index) (v.2 index)) →
    Abs.Rel (Ty.part child kids field) (absClosePart child kids field a)
      (Ty.closePart base child kids field v)
  | [], _, _, _, hf, _ => hf
  | head :: rest, _, _, _, hf, hk => ⟨hf, absChildrenOf_rel child head rest hk⟩

def absOpenFieldList (child : Nat → Ty) :
    {ctors : List (List Nat)} → (list : FieldList ctors) →
    Abs (Ty.sumOf (list.parts child)) →
    Option (Σ ctor : Fin ctors.length, AbsFieldList list ctor.val ×
      ((index : Fin (ctors.get ctor).length) → Abs (child ((ctors.get ctor).get index))))
  | _, .nil, _ => none
  | kids :: _, .cons field .nil, value =>
      some ⟨⟨0, Nat.succ_pos _⟩, absOpenPart child kids field value⟩
  | kids :: _ :: _, .cons field (.cons next rest), value =>
      match value with
      | AbsSum.top => none
      | .inl part => some ⟨⟨0, Nat.succ_pos _⟩, absOpenPart child kids field part⟩
      | .inr others =>
          (absOpenFieldList child (.cons next rest) others).map fun ⟨ctor, opened⟩ =>
            ⟨⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩, opened⟩

private theorem openLayer_cons_inr_aux (child : Nat → Ty) {kids head : List Nat}
    {tail : List (List Nat)} (field next : Ty) (rest : FieldList tail) :
    (v : (Ty.part child kids field).denote base ⊕
      (Ty.sumOf ((FieldList.cons next rest).parts child)).denote base) →
    match v with
    | Sum.inl _ => True
    | Sum.inr vothers =>
        FieldList.openLayer base child (ctors := kids :: head :: tail)
            (.cons field (.cons next rest)) v =
          match FieldList.openLayer base child (.cons next rest) vothers with
          | ⟨ctor, opened⟩ => ⟨⟨ctor.val + 1, Nat.succ_lt_succ ctor.isLt⟩, opened⟩
  | Sum.inl _ => trivial
  | Sum.inr _ => rfl

theorem absOpenFieldList_rel (child : Nat → Ty) :
    {ctors : List (List Nat)} → (list : FieldList ctors) →
    {a : Abs (Ty.sumOf (list.parts child))} → {v : (Ty.sumOf (list.parts child)).denote base} →
    Abs.Rel (Ty.sumOf (list.parts child)) a v →
    {layer : Σ ctor : Fin ctors.length, AbsFieldList list ctor.val ×
      ((index : Fin (ctors.get ctor).length) → Abs (child ((ctors.get ctor).get index)))} →
    absOpenFieldList child list a = some layer →
    ∃ same : (FieldList.openLayer base child list v).1 = layer.1,
      Abs.RelFieldList list layer.1.val layer.2.1 (same ▸ (FieldList.openLayer base child list v).2.1) ∧
      ∀ index : Fin (ctors.get layer.1).length,
        Abs.Rel (child ((ctors.get layer.1).get index)) (layer.2.2 index)
          ((same ▸ (FieldList.openLayer base child list v).2.2) index)
  | _, .nil, _, _, _, _, h => nomatch h
  | kids :: _, .cons field .nil, _, _, hrel, _, h => by
      cases h
      obtain ⟨hf, hk⟩ := absOpenPart_rel child kids field hrel
      exact ⟨rfl, hf, hk⟩
  | kids :: _ :: _, .cons field (.cons next rest), a, v, hrel, layer, h => by
      cases a with
      | top =>
          change none = some layer at h
          cases h
      | inl part =>
          change some _ = some layer at h
          cases h
          cases v with
          | inl vpart =>
              obtain ⟨hf, hk⟩ := absOpenPart_rel child kids field hrel
              exact ⟨rfl, hf, hk⟩
          | inr _ => exact hrel.elim
      | inr others =>
          change Option.map _ _ = some layer at h
          rw [Option.map_eq_some_iff] at h
          obtain ⟨inner, hinner, rfl⟩ := h
          have hstep := openLayer_cons_inr_aux child field next rest v
          cases v with
          | inl _ => exact hrel.elim
          | inr vothers =>
              dsimp only at hstep
              rw [hstep]
              obtain ⟨same, hf, hk⟩ := absOpenFieldList_rel child (.cons next rest) hrel hinner
              rcases inner with ⟨ic, ip⟩
              dsimp only at same hf hk ⊢
              generalize FieldList.openLayer base child (.cons next rest) vothers = ro at same hf hk ⊢
              rcases ro with ⟨rc, rp⟩
              dsimp only at same hf hk ⊢
              subst same
              exact ⟨rfl, hf, hk⟩

def absOpenLayer (child : Nat → Ty) :
    {children : Children} → (fields : Fields children) → (sort : Nat) →
    Abs (fields.layerOver child sort) →
    Option (Tree.Layer (Children.signature children)
      (fun sort ctor => AbsFields fields sort ctor.val)
      (fun sort => Abs (child sort)) sort)
  | _, .nil, _, _ => none
  | _, .cons head _, 0, value => absOpenFieldList child head value
  | _, .cons _ tail, sort + 1, value => absOpenLayer child tail sort value

theorem absOpenLayer_rel (child : Nat → Ty) :
    {children : Children} → (fields : Fields children) → (sort : Nat) →
    {a : Abs (fields.layerOver child sort)} → {v : (fields.layerOver child sort).denote base} →
    Abs.Rel (fields.layerOver child sort) a v →
    {layer : Tree.Layer (Children.signature children)
      (fun sort ctor => AbsFields fields sort ctor.val)
      (fun sort => Abs (child sort)) sort} →
    absOpenLayer child fields sort a = some layer →
    ∃ same : (Fields.openLayer base child fields sort v).1 = layer.1,
      Abs.RelFields fields sort layer.1.val layer.2.1 (same ▸ (Fields.openLayer base child fields sort v).2.1) ∧
      ∀ index,
        Abs.Rel (child ((Children.signature children).childSort sort layer.1 index))
          (layer.2.2 index)
          ((same ▸ (Fields.openLayer base child fields sort v).2.2) index)
  | _, .nil, _, _, _, _, _, h => nomatch h
  | _, .cons head _, 0, _, _, hrel, _, h => absOpenFieldList_rel child head hrel h
  | _, .cons _ tail, sort + 1, _, _, hrel, _, h => absOpenLayer_rel child tail sort hrel h

def absCloseFieldList (child : Nat → Ty) :
    {ctors : List (List Nat)} → (list : FieldList ctors) →
    (Σ ctor : Fin ctors.length, AbsFieldList list ctor.val ×
      ((index : Fin (ctors.get ctor).length) → Abs (child ((ctors.get ctor).get index)))) →
    Abs (Ty.sumOf (list.parts child))
  | _, .nil, layer => layer.1.elim0
  | kids :: _, .cons field .nil, ⟨⟨0, _⟩, opened⟩ => absClosePart child kids field opened
  | _, .cons _ .nil, ⟨⟨_ + 1, bound⟩, _⟩ => absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | kids :: _ :: _, .cons field (.cons _ _), ⟨⟨0, _⟩, opened⟩ =>
      .inl (absClosePart child kids field opened)
  | _ :: _ :: _, .cons _ (.cons next rest), ⟨⟨ctor + 1, bound⟩, opened⟩ =>
      .inr (absCloseFieldList child (.cons next rest) ⟨⟨ctor, Nat.lt_of_succ_lt_succ bound⟩, opened⟩)

theorem absCloseFieldList_rel (child : Nat → Ty) :
    {ctors : List (List Nat)} → (list : FieldList ctors) →
    (ctor : Fin ctors.length) →
    {af : AbsFieldList list ctor.val} → {vf : list.fieldDenote base ctor.val} →
    {ak : (index : Fin (ctors.get ctor).length) → Abs (child ((ctors.get ctor).get index))} →
    {vk : (index : Fin (ctors.get ctor).length) → (child ((ctors.get ctor).get index)).denote base} →
    Abs.RelFieldList list ctor.val af vf →
    (∀ index, Abs.Rel (child ((ctors.get ctor).get index)) (ak index) (vk index)) →
    Abs.Rel (Ty.sumOf (list.parts child)) (absCloseFieldList child list ⟨ctor, af, ak⟩)
      (FieldList.closeLayer base child list ⟨ctor, vf, vk⟩)
  | _, .nil, ctor, _, _, _, _, _, _ => ctor.elim0
  | kids :: _, .cons field .nil, ⟨0, _⟩, _, _, _, _, hf, hk =>
      absClosePart_rel child kids field hf hk
  | _, .cons _ .nil, ⟨_ + 1, bound⟩, _, _, _, _, _, _ =>
      absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | kids :: _ :: _, .cons field (.cons _ _), ⟨0, _⟩, _, _, _, _, hf, hk =>
      absClosePart_rel child kids field hf hk
  | _ :: _ :: _, .cons _ (.cons next rest), ⟨ctor + 1, bound⟩, _, _, _, _, hf, hk =>
      absCloseFieldList_rel child (.cons next rest) ⟨ctor, Nat.lt_of_succ_lt_succ bound⟩ hf hk

def absCloseLayer (child : Nat → Ty) :
    {children : Children} → (fields : Fields children) → (sort : Nat) →
    Tree.Layer (Children.signature children)
      (fun sort ctor => AbsFields fields sort ctor.val)
      (fun sort => Abs (child sort)) sort →
    Abs (fields.layerOver child sort)
  | _, .nil, _, layer => layer.1.elim0
  | _, .cons head _, 0, layer => absCloseFieldList child head layer
  | _, .cons _ tail, sort + 1, layer => absCloseLayer child tail sort layer

theorem absCloseLayer_rel (child : Nat → Ty) :
    {children : Children} → (fields : Fields children) → (sort : Nat) →
    (ctor : (Children.signature children).Ctor sort) →
    {af : AbsFields fields sort ctor.val} → {vf : fields.fieldDenote base sort ctor.val} →
    {ak : (index : Fin ((Children.signature children).arity sort ctor)) →
      Abs (child ((Children.signature children).childSort sort ctor index))} →
    {vk : (index : Fin ((Children.signature children).arity sort ctor)) →
      (child ((Children.signature children).childSort sort ctor index)).denote base} →
    Abs.RelFields fields sort ctor.val af vf →
    (∀ index, Abs.Rel (child ((Children.signature children).childSort sort ctor index)) (ak index) (vk index)) →
    Abs.Rel (fields.layerOver child sort) (absCloseLayer child fields sort ⟨ctor, af, ak⟩)
      (Fields.closeLayer base child fields sort ⟨ctor, vf, vk⟩)
  | _, .nil, _, ctor, _, _, _, _, _, _ => ctor.elim0
  | _, .cons head _, 0, ctor, _, _, _, _, hf, hk => absCloseFieldList_rel child head ctor hf hk
  | _, .cons _ tail, sort + 1, ctor, _, _, _, _, hf, hk => absCloseLayer_rel child tail sort ctor hf hk

def absAlgebraAt (child : Nat → Ty) :
    {children : Children} → (fields : Fields children) → (result : Nat → Ty) →
    Abs (Fields.algebraOver child fields result) →
    (sort : Nat) → Abs (fields.layerOver child sort) → Abs (result sort)
  | _, .nil, result, _, sort, _ => Abs.top (result sort)
  | _, .cons _ .nil, _, function, 0, layer => function layer
  | _, .cons _ .nil, result, _, sort + 1, _ => Abs.top (result (sort + 1))
  | _, .cons _ (.cons _ _), _, value, 0, layer => value.1 layer
  | _, .cons _ (.cons next rest), result, value, sort + 1, layer =>
      absAlgebraAt child (.cons next rest) (fun s => result (s + 1)) value.2 sort layer

theorem absAlgebraAt_rel (child : Nat → Ty) :
    {children : Children} → (fields : Fields children) → (result : Nat → Ty) →
    {af : Abs (Fields.algebraOver child fields result)} →
    {vf : (Fields.algebraOver child fields result).denote base} →
    Abs.Rel (Fields.algebraOver child fields result) af vf →
    (sort : Nat) →
    {al : Abs (fields.layerOver child sort)} → {vl : (fields.layerOver child sort).denote base} →
    Abs.Rel (fields.layerOver child sort) al vl →
    Abs.Rel (result sort) (absAlgebraAt child fields result af sort al)
      (Fields.algebraAt base child fields result vf sort vl)
  | _, .nil, result, _, _, _, sort, _, _, _ => Abs.rel_top (result sort) _
  | _, .cons _ .nil, _, _, _, hf, 0, _, _, hl => hf _ _ hl
  | _, .cons _ .nil, result, _, _, _, sort + 1, _, _, _ => Abs.rel_top (result (sort + 1)) _
  | _, .cons _ (.cons _ _), _, _, _, hf, 0, _, _, hl => hf.1 _ _ hl
  | _, .cons _ (.cons next rest), result, _, _, hf, sort + 1, _, _, hl =>
      absAlgebraAt_rel child (.cons next rest) (fun s => result (s + 1)) hf.2 sort hl

end DataLayer

def absEncodeList (element : Ty) : List (Abs element) → Abs (Ty.list element)
  | [] =>
      AbsTree.node (signature := Children.signature Ch.Syntax.List.Declaration.children)
        (Field := fun sort ctor => AbsFields (Ch.Syntax.List.Declaration.fields element) sort ctor.val)
        (sort := 0) ⟨0, by decide⟩ () (fun index => index.elim0)
  | head :: tail =>
      AbsTree.node (signature := Children.signature Ch.Syntax.List.Declaration.children)
        (Field := fun sort ctor => AbsFields (Ch.Syntax.List.Declaration.fields element) sort ctor.val)
        (sort := 0) ⟨1, by decide⟩ head (fun index => by
          cases index with
          | mk index bound =>
              cases index with
              | zero => exact absEncodeList element tail
              | succ index =>
                  change index + 1 < 1 at bound
                  omega)

theorem absEncodeList_index_rel (shape : Shape) :
    (indices : List (Shape.Index shape)) →
    Abs.Rel (Ty.list (.index shape)) (absEncodeList (.index shape) (indices.map some))
      (encodeList base (.index shape) indices)
  | [] =>
      AbsTree.Lift.node (signature := Children.signature Ch.Syntax.List.Declaration.children)
        ⟨0, by decide⟩ trivial (fun index => index.elim0)
  | idx :: rest =>
      AbsTree.Lift.node (signature := Children.signature Ch.Syntax.List.Declaration.children)
        ⟨1, by decide⟩ (fun _ h => Option.some.inj h) (fun index => by
        cases index with
        | mk index bound =>
            cases index with
            | zero => exact absEncodeList_index_rel shape rest
            | succ index =>
                change index + 1 < 1 at bound
                omega)

def evalLiteral : {place : LiteralPlace} → {ty : Ty} → (form : LiteralForm place ty) →
    form.Carrier → Abs ty
  | _, _, .bool, b => some b
  | _, _, .nat, n => some n
  | _, _, .atom, s => some s
  | _, _, .real d, q => AbsReal.ofDomain d (AbsReal.ofRat q.val)
  | _, _, .index _, i => some i
  | _, _, .tensor _ inner, f => fun idx => evalLiteral inner (f.apply idx)
  | _, _, .product left right, pair => (evalLiteral left pair.1, evalLiteral right pair.2)

theorem evalLiteral_rel : {place : LiteralPlace} → {ty : Ty} → (form : LiteralForm place ty) →
    (value : form.Carrier) → Abs.Rel ty (evalLiteral form value) (form.denote base value)
  | _, _, .bool, _ => fun _ h => Option.some.inj h
  | _, _, .nat, _ => fun _ h => Option.some.inj h
  | _, _, .atom, _ => fun _ h => Option.some.inj h
  | _, _, .real d, q => AbsReal.holds_ofDomain (x := ⟨Dedekind.selection.ofRat q.val, _⟩) (AbsReal.holds_ofRat q.val)
  | _, _, .index _, _ => fun _ h => Option.some.inj h
  | _, _, .tensor _ inner, f => fun idx => evalLiteral_rel inner (f.apply idx)
  | _, _, .product left right, pair => ⟨evalLiteral_rel left pair.1, evalLiteral_rel right pair.2⟩

def evalUnary : {operand result : Ty} → UnaryOp operand result → Abs operand → Abs result
  | .real d, .real e, .widen _, a => AbsReal.ofDomain e (AbsReal.ofDomain d a)
  | _, _, .clamp, a => AbsReal.clamp a
  | _, _, .classify d, a =>
      match d with
      | .all => .inr a
      | .positive => if a.gtZero then .inr { a with gtZero := true } else AbsSum.top
      | .nonzero => if a.gtZero then .inr a else AbsSum.top
      | .nonneg => if a.gtZero then .inr a else AbsSum.top
      | .aboveMinusOne => if a.gtZero then .inr a else AbsSum.top
      | .unitInterval => AbsSum.top
  | .real d, .real r, .sqrt _, a => AbsReal.ofDomain r (AbsReal.sqrt d a)
  | _, _, .exp, _ => AbsReal.positive
  | _, _, .log, _ => AbsReal.top
  | _, _, .log1p, _ => AbsReal.top
  | _, _, .natToReal, n =>
      match n with
      | some k => AbsReal.ofRat (k : Rat)
      | none => AbsReal.top
  | _, _, .natFloor, _ => none
  | _, _, .neg, _ => AbsReal.top
  | _, _, .lgamma, _ => AbsReal.top
  | _, _, .sin, _ => AbsReal.top
  | _, _, .cos, _ => AbsReal.top
  | _, _, .atan, _ => AbsReal.top
  | _, _, .normalCdf, _ => AbsReal.top
  | _, _, .logNormalCdf, _ => AbsReal.top
  | _, _, .tanh, _ => AbsReal.top
  | _, _, .logistic, _ => AbsReal.top

theorem evalUnary_rel : {operand result : Ty} → (op : UnaryOp operand result) →
    {a : Abs operand} → {v : operand.denote base} → Abs.Rel operand a v →
    Abs.Rel result (evalUnary op a) (op.eval base v)
  | .real d, .real e, .widen le, _, v, h =>
      AbsReal.holds_ofDomain (x := ⟨v.val, base.mono le v.property⟩) (AbsReal.holds_ofDomain (x := v) h)
  | _, _, .clamp, _, _, h => AbsReal.holds_clamp h
  | _, _, .classify d, a, v, h => by
      cases d with
      | all =>
          simp only [evalUnary, UnaryOp.eval]
          change Abs.Rel (.sum .unit (.real .all)) (.inr a) (Carrier.Base.classify (base.In .all) v.val)
          rw [Carrier.Base.classify_of_holds (holds := base.In .all) trivial]
          exact h
      | positive =>
          simp only [evalUnary]
          split
          next pos =>
            have hpos : Dedekind.lt Dedekind.zero v.val := h.1 pos
            simp only [UnaryOp.eval]
            change Abs.Rel (.sum .unit (.real .positive)) _ (Carrier.Base.classify (base.In .positive) v.val)
            rw [Carrier.Base.classify_of_holds (holds := base.In .positive) hpos]
            exact ⟨fun _ => hpos, h.2.1, h.2.2.1, h.2.2.2⟩
          next => exact trivial
      | nonzero =>
          simp only [evalUnary]
          split
          next pos =>
            have hnz : v.val ≠ Dedekind.zero := Dedekind.nonzero_of_positive (h.1 pos)
            simp only [UnaryOp.eval]
            change Abs.Rel (.sum .unit (.real .nonzero)) _ (Carrier.Base.classify (base.In .nonzero) v.val)
            rw [Carrier.Base.classify_of_holds (holds := base.In .nonzero) hnz]
            exact h
          next => exact trivial
      | nonneg =>
          simp only [evalUnary]
          split
          next pos =>
            have hnn : Dedekind.le Dedekind.zero v.val := Dedekind.le_of_lt (h.1 pos)
            simp only [UnaryOp.eval]
            change Abs.Rel (.sum .unit (.real .nonneg)) _ (Carrier.Base.classify (base.In .nonneg) v.val)
            rw [Carrier.Base.classify_of_holds (holds := base.In .nonneg) hnn]
            exact h
          next => exact trivial
      | aboveMinusOne =>
          simp only [evalUnary]
          split
          next pos =>
            have hab : base.In .aboveMinusOne v.val :=
              Domain.Holds.mono (d := .positive) (e := .aboveMinusOne) rfl (h.1 pos)
            simp only [UnaryOp.eval]
            change Abs.Rel (.sum .unit (.real .aboveMinusOne)) _ (Carrier.Base.classify (base.In .aboveMinusOne) v.val)
            rw [Carrier.Base.classify_of_holds (holds := base.In .aboveMinusOne) hab]
            exact h
          next => exact trivial
      | unitInterval => exact trivial
  | .real d, .real r, .sqrt row, _, v, h =>
      AbsReal.holds_ofDomain (x := ⟨base.sqrt ⟨v.val, _⟩, base.sqrt_mem row v.property⟩)
        (AbsReal.holds_sqrt h)
  | _, _, .exp, _, v, _ => AbsReal.holds_positive (base.exp_mem v.val)
  | _, _, .log, _, _, _ => AbsReal.holds_top _
  | _, _, .log1p, _, _, _ => AbsReal.holds_top _
  | _, _, .natToReal, a, v, h => by
      cases a with
      | none => exact AbsReal.holds_top _
      | some k =>
          have eq : v = k := h k rfl
          exact eq ▸ AbsReal.holds_ofRat (k : Rat)
  | _, _, .natFloor, _, _, _ => fun _ h => nomatch h
  | _, _, .neg, _, _, _ => AbsReal.holds_top _
  | _, _, .lgamma, _, _, _ => AbsReal.holds_top _
  | _, _, .sin, _, _, _ => AbsReal.holds_top _
  | _, _, .cos, _, _, _ => AbsReal.holds_top _
  | _, _, .atan, _, _, _ => AbsReal.holds_top _
  | _, _, .normalCdf, _, _, _ => AbsReal.holds_top _
  | _, _, .logNormalCdf, _, _, _ => AbsReal.holds_top _
  | _, _, .tanh, _, _, _ => AbsReal.holds_top _
  | _, _, .logistic, _, _, _ => AbsReal.holds_top _

def evalBinary : {left right result : Ty} → BinaryOp left right result →
    Abs left → Abs right → Abs result
  | _, _, _, .add (d := d) (e := e) (r := r) _, a, b =>
      AbsReal.ofDomain r (AbsReal.add d e a b)
  | _, _, _, .mul (d := d) (e := e) (r := r) _, a, b =>
      AbsReal.ofDomain r (AbsReal.mul d e a b)
  | _, _, _, .sub, a, b => AbsReal.sub a b
  | _, _, _, .div (d := d) (e := e) (r := r) _, a, b =>
      AbsReal.ofDomain r (AbsReal.div d e a b)
  | _, _, _, .lt _, a, b => AbsReal.lt a b
  | _, _, _, .natEq, a, b => Option.bind a fun m => Option.map (Nat.beq m) b
  | _, _, _, .natAdd, a, b => Option.bind a fun m => Option.map (Nat.add m) b
  | _, _, _, .natSub, a, b => Option.bind a fun m => Option.map (Nat.sub m) b
  | _, _, _, .natMul, a, b => Option.bind a fun m => Option.map (Nat.mul m) b
  | _, _, _, .natDiv, a, b => Option.bind a fun m => Option.map (Nat.div m) b
  | _, _, _, .natMod, a, b => Option.bind a fun m => Option.map (Nat.mod m) b
  | _, _, _, .natLt, a, b => Option.bind a fun m => Option.map (Nat.blt m) b

theorem evalBinary_rel : {left right result : Ty} → (op : BinaryOp left right result) →
    {a : Abs left} → {b : Abs right} → {u : left.denote base} → {v : right.denote base} →
    Abs.Rel left a u → Abs.Rel right b v →
    Abs.Rel result (evalBinary op a b) (op.eval base u v)
  | _, _, _, .add row, _, _, u, v, ha, hb =>
      AbsReal.holds_ofDomain (x := ⟨base.add u.val v.val, base.add_mem row u.property v.property⟩)
        (AbsReal.holds_add ha hb)
  | _, _, _, .mul row, _, _, u, v, ha, hb =>
      AbsReal.holds_ofDomain (x := ⟨base.mul u.val v.val, base.mul_mem row u.property v.property⟩)
        (AbsReal.holds_mul ha hb)
  | _, _, _, .sub, _, _, _, _, ha, hb => AbsReal.holds_sub ha hb
  | _, _, _, .div row, _, _, u, v, ha, hb =>
      AbsReal.holds_ofDomain
        (x := ⟨base.div u.val ⟨v.val, base.mono (Domain.divRow_le row) v.property⟩,
          base.div_mem row u.property v.property⟩)
        (AbsReal.holds_div ha hb)
  | _, _, _, .lt _, _, _, _, _, ha, hb => fun _ eq => AbsReal.lt_sound ha hb eq
  | _, _, _, .natEq, _, _, _, _, ha, hb => rel_optBin Nat.beq ha hb
  | _, _, _, .natAdd, _, _, _, _, ha, hb => rel_optBin Nat.add ha hb
  | _, _, _, .natSub, _, _, _, _, ha, hb => rel_optBin Nat.sub ha hb
  | _, _, _, .natMul, _, _, _, _, ha, hb => rel_optBin Nat.mul ha hb
  | _, _, _, .natDiv, _, _, _, _, ha, hb => rel_optBin Nat.div ha hb
  | _, _, _, .natMod, _, _, _, _, ha, hb => rel_optBin Nat.mod ha hb
  | _, _, _, .natLt, _, _, _, _, ha, hb => rel_optBin Nat.blt ha hb

def evalNullary : {result : Ty} → NullaryOp result → Abs result
  | _, .pi => AbsReal.positive
  | _, .positions shape => absEncodeList (.index shape) ((Shape.enumerate shape).map some)

theorem evalNullary_rel : {result : Ty} → (op : NullaryOp result) →
    Abs.Rel result (evalNullary op) (op.eval base)
  | _, .pi => AbsReal.holds_positive base.pi_mem
  | _, .positions shape => absEncodeList_index_rel shape (Shape.enumerate shape)

def evalReduce {shape : Shape} (op : Reduction) : {element : Ty} → Numeric element →
    (Shape.Index shape → Abs element) → Abs element
  | _, .real d _, f =>
      match op with
      | .sum =>
          (Shape.enumerate shape).foldr (fun idx acc => AbsReal.add d d (f idx) acc)
            (AbsReal.ofRat 0)
      | .prod =>
          (Shape.enumerate shape).foldr (fun idx acc => AbsReal.mul d d (f idx) acc)
            (AbsReal.ofRat 1)
      | .max | .min => AbsReal.ofDomain d AbsReal.top

theorem evalReduce_rel {shape : Shape} (op : Reduction) : {element : Ty} →
    (numeric : Numeric element) →
    {f : Shape.Index shape → Abs element} → {g : Shape.Index shape → element.denote base} →
    (∀ idx, Abs.Rel element (f idx) (g idx)) →
    Abs.Rel element (evalReduce op numeric f) (base.reduce op numeric g)
  | _, .real d row, f, g, h => by
      cases op with
      | sum =>
          change AbsReal.Holds _ (Shape.fold _ _ g).val
          unfold evalReduce Shape.fold
          suffices ∀ l : List (Shape.Index shape),
              AbsReal.Holds (l.foldr (fun idx acc => AbsReal.add d d (f idx) acc) (AbsReal.ofRat 0))
                (l.foldr (fun idx (acc : base.Refined d) =>
                  (⟨base.add (g idx).val acc.val,
                    base.add_mem (Domain.numeric_add row) (g idx).property acc.property⟩ : base.Refined d))
                  (⟨base.rat 0, base.rat_mem (Domain.numeric_zero row)⟩ : base.Refined d)).val from this _
          intro l
          induction l with
          | nil => exact AbsReal.holds_ofRat 0
          | cons idx rest ih => exact AbsReal.holds_add (h idx) ih
      | prod =>
          change AbsReal.Holds _ (Shape.fold _ _ g).val
          unfold evalReduce Shape.fold
          suffices ∀ l : List (Shape.Index shape),
              AbsReal.Holds (l.foldr (fun idx acc => AbsReal.mul d d (f idx) acc) (AbsReal.ofRat 1))
                (l.foldr (fun idx (acc : base.Refined d) =>
                  (⟨base.mul (g idx).val acc.val,
                    base.mul_mem (Domain.numeric_mul row) (g idx).property acc.property⟩ : base.Refined d))
                  (⟨base.rat 1, base.rat_mem (Domain.numeric_one row)⟩ : base.Refined d)).val from this _
          intro l
          induction l with
          | nil => exact AbsReal.holds_ofRat 1
          | cons idx rest ih => exact AbsReal.holds_mul (h idx) ih
      | max => exact AbsReal.holds_ofDomain (AbsReal.holds_top _)
      | min => exact AbsReal.holds_ofDomain (AbsReal.holds_top _)

def evalTensorIndex {shape : Shape} {element : Ty} (tensor : Shape.Index shape → Abs element)
    (index : Option (Shape.Index shape)) : Abs element :=
  match index with
  | some idx => tensor idx
  | none =>
      match Shape.enumerate shape with
      | [] => Abs.top element
      | first :: rest => rest.foldl (fun acc idx => Abs.join element acc (tensor idx)) (tensor first)

theorem evalTensorIndex_rel {shape : Shape} {element : Ty}
    {tensor : Shape.Index shape → Abs element} {realTensor : Shape.Index shape → element.denote base}
    (ht : ∀ idx, Abs.Rel element (tensor idx) (realTensor idx))
    {index : Option (Shape.Index shape)} {realIndex : Shape.Index shape}
    (hi : ∀ i, index = some i → realIndex = i) :
    Abs.Rel element (evalTensorIndex tensor index) (realTensor realIndex) := by
  cases index with
  | some idx =>
      rw [hi idx rfl]
      exact ht idx
  | none =>
      have mem : realIndex ∈ Shape.enumerate shape := Shape.mem_enumerate shape realIndex
      unfold evalTensorIndex
      cases henum : Shape.enumerate shape with
      | nil => rw [henum] at mem; cases mem
      | cons first rest =>
          rw [henum] at mem
          suffices ∀ (acc : Abs element) (l : List (Shape.Index shape)),
              (Abs.Rel element acc (realTensor realIndex) ∨ realIndex ∈ l) →
              Abs.Rel element (l.foldl (fun a idx => Abs.join element a (tensor idx)) acc)
                (realTensor realIndex) by
            apply this (tensor first) rest
            rcases List.mem_cons.mp mem with rfl | hrest
            · exact Or.inl (ht realIndex)
            · exact Or.inr hrest
          intro acc l
          induction l generalizing acc with
          | nil =>
              intro hor
              rcases hor with hacc | hmem
              · exact hacc
              · cases hmem
          | cons hd tl ih =>
              intro hor
              apply ih
              rcases hor with hacc | hmem
              · exact Or.inl (Abs.rel_join_left element hacc)
              · rcases List.mem_cons.mp hmem with rfl | htl
                · exact Or.inl (Abs.rel_join_right element (ht realIndex))
                · exact Or.inr htl

def forceBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

theorem forceBool_eq {α : Type} (b : Bool) (k : Bool → α) : forceBool b k = k b := by
  cases b <;> rfl

def forceReal {α : Type} (r : AbsReal) (k : AbsReal → α) : α :=
  match r with
  | ⟨g, o, l, z⟩ =>
      forceBool g fun g =>
        forceBool o fun o =>
          forceBool l fun l =>
            forceBool z fun z => k ⟨g, o, l, z⟩

theorem forceReal_eq {α : Type} (r : AbsReal) (k : AbsReal → α) : forceReal r k = k r := by
  cases r with
  | mk g o l z => simp only [forceReal, forceBool_eq]

def Abs.force : (ty : Ty) → {α : Type} → Abs ty → (Abs ty → α) → α
  | .unit, _, _, k => k ()
  | .bool, _, a, k =>
      match a with
      | none => k none
      | some b => forceBool b fun b => k (some b)
  | .atom, _, a, k =>
      match a with
      | none => k none
      | some s => k (some s)
  | .nat, _, a, k =>
      match a with
      | none => k none
      | some n => k (some n)
  | .real _, _, a, k => forceReal a k
  | .index _, _, a, k =>
      match a with
      | none => k none
      | some idx => k (some idx)
  | .product left right, _, a, k =>
      match a with
      | (a1, a2) => Abs.force left a1 fun x => Abs.force right a2 fun y => k (x, y)
  | .sum left right, _, a, k =>
      match a with
      | AbsSum.top => k AbsSum.top
      | .inl x => Abs.force left x fun x => k (.inl x)
      | .inr y => Abs.force right y fun y => k (.inr y)
  | .arrow _ _, _, f, k => k f
  | .tensor _ _, _, f, k => k f
  | .thunk _ _, _, _, k => k ()
  | .data _ _ _, _, a, k => k a

theorem Abs.force_eq : (ty : Ty) → {α : Type} → (a : Abs ty) → (k : Abs ty → α) →
    Abs.force ty a k = k a
  | .unit, _, _, _ => rfl
  | .bool, _, none, _ => rfl
  | .bool, _, some b, k => forceBool_eq b fun x => k (some x)
  | .atom, _, none, _ => rfl
  | .atom, _, some _, _ => rfl
  | .nat, _, none, _ => rfl
  | .nat, _, some _, _ => rfl
  | .real _, _, a, k => forceReal_eq a k
  | .index _, _, none, _ => rfl
  | .index _, _, some _, _ => rfl
  | .product left right, _, (x, y), k => by
      simp only [Abs.force, Abs.force_eq left x, Abs.force_eq right y]
  | .sum _ _, _, AbsSum.top, _ => rfl
  | .sum left _, _, .inl x, k => Abs.force_eq left x fun u => k (.inl u)
  | .sum _ right, _, .inr y, k => Abs.force_eq right y fun u => k (.inr u)
  | .arrow _ _, _, _, _ => rfl
  | .tensor _ _, _, _, _ => rfl
  | .thunk _ _, _, _, _ => rfl
  | .data _ _ _, _, _, _ => rfl

noncomputable def evalAbs {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    AbsJDen context judgment :=
  Phrase.rec (motive := fun context judgment _ => AbsJDen context judgment)
    (var := fun boundVar env => getAbs boundVar env)
    (unit := fun _ => ())
    (atomEq := fun _ _ l r env =>
      Option.bind (l env) fun lv => Option.map (fun rv => (String.decEq lv rv).decide) (r env))
    (indexEq := fun {_ shape} _ _ l r env =>
      Option.bind (l env) fun lv => Option.map (Shape.indexEqual shape lv) (r env))
    (indexArith := fun op _ _ l r env =>
      match l env, r env with
      | some lv, some rv =>
          match op.eval lv rv with
          | .inl (.inl idx) => .inl (.inl (some idx))
          | .inl (.inr idx) => .inl (.inr (some idx))
          | .inr idx => .inr (some idx)
      | _, _ => AbsSum.top)
    (literal := fun form value _ => evalLiteral form value)
    (pair := fun _ _ l r env => (l env, r env))
    (projectFirst := fun _ c env => (c env).1)
    (projectSecond := fun _ c env => (c env).2)
    (inl := fun _ c env => .inl (c env))
    (inr := fun _ c env => .inr (c env))
    (valueSumCases := fun {_ leftTy rightTy resTy} _ _ _ sc l r env =>
      match sc env with
      | .inl a => l (a, env)
      | .inr b => r (b, env)
      | AbsSum.top => Abs.join resTy (l (Abs.top leftTy, env)) (r (Abs.top rightTy, env)))
    (lam := fun _ body env arg => body (arg, env))
    (app := fun {_ argTy _} _ _ fn arg env => Abs.force argTy (arg env) (fn env))
    (ite := fun {_ resTy} _ _ _ cond l r env =>
      match cond env with
      | some true => l env
      | some false => r env
      | none => Abs.join resTy (l env) (r env))
    (nullary := fun op _ => evalNullary op)
    (unary := fun op _ c env => evalUnary op (c env))
    (binary := fun op _ _ l r env => evalBinary op (l env) (r env))
    (reduce := fun op numeric _ t env => evalReduce op numeric (t env))
    (tabulate := fun _ body env idx => body (some idx, env))
    (tensorIndex := fun _ _ t i env => evalTensorIndex (t env) (i env))
    (dotGeneral := fun {_ _ _ outShape element} _ _ _ _ _ _ _ _ => Abs.top (.tensor outShape element))
    (scatterAdd := fun {_ targetShape _ element} _ _ _ _ _ _ _ _ => Abs.top (.tensor targetShape element))
    (argsNil := fun _ => ())
    (argsCons := fun _ _ f r env => (f env, r env))
    (ret := fun _ _ => ⟨⟩)
    (prim := fun _ _ _ => ⟨⟩)
    (lift := fun _ _ => ⟨⟩)
    (bind := fun _ _ _ _ => ⟨⟩)
    (score := fun _ _ => ⟨⟩)
    (sumCases := fun _ _ _ _ _ _ => ⟨⟩)
    (superpose := fun _ _ _ => ⟨⟩)
    (mem := fun _ _ _ => ⟨⟩)
    (vmap := fun _ _ _ _ => ⟨⟩)
    (thunk := fun _ _ _ => ())
    (force := fun _ _ => ⟨⟩)
    (promote := fun _ _ => ⟨⟩)
    (fail := ⟨⟩)
    (fix := fun _ _ _ _ => ⟨⟩)
    (foldM := fun _ _ _ _ _ _ => ⟨⟩)
    (normalizeTotal := fun _ _ => ⟨⟩)
    (roll := fun {_ children fields sort} _ c env =>
      match absOpenLayer (.data children fields) fields sort (c env) with
      | some layer => .node layer.1 layer.2.1 layer.2.2
      | none => AbsTree.top)
    (unroll := fun {_ children fields sort layer} _ same c env =>
      match c env with
      | .node ctor field kids => same.down ▸ absCloseLayer (.data children fields) fields sort ⟨ctor, field, kids⟩
      | AbsTree.top => Abs.top layer)
    (fold := fun {_ _ fields results _ _} _ _ same alg tree env =>
      let algVal := alg env
      same.down ▸ AbsTree.fold (fun s => Abs.top (results.getD s .unit))
        (fun s layer =>
          absAlgebraAt (fun c => results.getD c .unit) fields (fun c => results.getD c .unit) algVal s
            (absCloseLayer (fun c => results.getD c .unit) fields s layer))
        (tree env))
    (memRec := fun _ _ _ _ _ _ => ⟨⟩)
    (rankFix := fun _ _ _ _ _ _ _ => ⟨⟩)
    phrase

private theorem evalAbs_indexArith {context : Ctx} {n m : Nat} (op : IndexArith)
    (left : Phrase context (.val (.index [n]))) (right : Phrase context (.val (.index [m])))
    (env : AbsEnv context) :
    evalAbs (.indexArith op left right) env =
      match evalAbs left env, evalAbs right env with
      | some lv, some rv =>
          match op.eval lv rv with
          | .inl (.inl idx) => .inl (.inl (some idx))
          | .inl (.inr idx) => .inl (.inr (some idx))
          | .inr idx => .inr (some idx)
      | _, _ => AbsSum.top := rfl

private theorem evalAbs_valueSumCases {context : Ctx} {leftTy rightTy resTy : Ty}
    (scrutinee : Phrase context (.val (.sum leftTy rightTy)))
    (left : Phrase (leftTy :: context) (.val resTy))
    (right : Phrase (rightTy :: context) (.val resTy)) (env : AbsEnv context) :
    evalAbs (.valueSumCases scrutinee left right) env =
      match evalAbs scrutinee env with
      | .inl a => evalAbs left (a, env)
      | .inr b => evalAbs right (b, env)
      | AbsSum.top => Abs.join resTy (evalAbs left (Abs.top leftTy, env)) (evalAbs right (Abs.top rightTy, env)) := rfl

private theorem evalAbs_app {context : Ctx} {argTy resTy : Ty}
    (fn : Phrase context (.val (.arrow argTy resTy))) (arg : Phrase context (.val argTy))
    (env : AbsEnv context) :
    evalAbs (.app fn arg) env = Abs.force argTy (evalAbs arg env) (evalAbs fn env) := rfl

private theorem evalAbs_ite {context : Ctx} {resTy : Ty}
    (cond : Phrase context (.val .bool)) (left right : Phrase context (.val resTy))
    (env : AbsEnv context) :
    evalAbs (.ite cond left right) env =
      match evalAbs cond env with
      | some true => evalAbs left env
      | some false => evalAbs right env
      | none => Abs.join resTy (evalAbs left env) (evalAbs right env) := rfl

private theorem evalAbs_roll {context : Ctx} {children : Children} {fields : Fields children} {sort : Nat}
    (child : Phrase context (.val (Ty.layer children fields sort))) (env : AbsEnv context) :
    evalAbs (.roll child) env =
      match absOpenLayer (.data children fields) fields sort (evalAbs child env) with
      | some layer => .node layer.1 layer.2.1 layer.2.2
      | none => AbsTree.top := rfl

private theorem evalAbs_unroll {context : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} {layer : Ty} (child : Phrase context (.val (.data children fields sort)))
    (same : PLift (Ty.layer children fields sort = layer)) (env : AbsEnv context) :
    evalAbs (.unroll child same) env =
      match evalAbs child env with
      | .node ctor field kids => same.down ▸ absCloseLayer (.data children fields) fields sort ⟨ctor, field, kids⟩
      | AbsTree.top => Abs.top layer := rfl

private theorem evalAbs_fold {context : Ctx} {children : Children} {fields : Fields children}
    {results : List Ty} {sort : Nat} {result : Ty}
    (algebra : Phrase context (.val (Ty.algebra fields results)))
    (tree : Phrase context (.val (.data children fields sort)))
    (same : PLift (results.getD sort .unit = result)) (env : AbsEnv context) :
    evalAbs (.fold algebra tree same) env =
      same.down ▸ AbsTree.fold (fun s => Abs.top (results.getD s .unit))
        (fun s layer =>
          absAlgebraAt (fun c => results.getD c .unit) fields (fun c => results.getD c .unit)
            (evalAbs algebra env) s
            (absCloseLayer (fun c => results.getD c .unit) fields s layer))
        (evalAbs tree env) := rfl

private theorem absTree_fold_node {Sorts : Type} {signature : Signature Sorts}
    {Field : (sort : Sorts) → signature.Ctor sort → Type} {Result : Sorts → Type}
    (topResult : ∀ sort, Result sort)
    (algebra : ∀ sort, Tree.Layer signature Field Result sort → Result sort)
    {sort : Sorts} (ctor : signature.Ctor sort) (field : Field sort ctor)
    (children : (index : Fin (signature.arity sort ctor)) →
      AbsTree signature Field (signature.childSort sort ctor index)) :
    AbsTree.fold topResult algebra (.node ctor field children) =
      algebra sort ⟨ctor, field, fun i => AbsTree.fold topResult algebra (children i)⟩ := rfl

theorem evalAbs_sound : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) →
    JRel context judgment (evalAbs phrase) (phrase.evalV base)
  | _, _, .var boundVar => fun _ _ henv => by
      simp only [evalAbs, phrase_eval]
      exact getAbs_rel boundVar henv
  | _, _, .unit => fun _ _ _ => trivial
  | _, _, .atomEq left right => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact rel_optBin (fun l r => (String.decEq l r).decide)
        (evalAbs_sound left absEnv realEnv henv) (evalAbs_sound right absEnv realEnv henv)
  | _, _, .indexEq (shape := shape) left right => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact rel_optBin (Shape.indexEqual shape)
        (evalAbs_sound left absEnv realEnv henv) (evalAbs_sound right absEnv realEnv henv)
  | _, _, .indexArith op left right => fun absEnv realEnv henv => by
      have hl := evalAbs_sound left absEnv realEnv henv
      have hr := evalAbs_sound right absEnv realEnv henv
      simp only [evalAbs_indexArith, phrase_eval]
      cases h1 : evalAbs left absEnv <;> cases h2 : evalAbs right absEnv
      · exact trivial
      · exact trivial
      · exact trivial
      · rw [hl _ h1, hr _ h2]
        dsimp only
        cases hop : op.eval _ _ with
        | inl inner =>
            cases inner with
            | inl idx => exact fun _ h => Option.some.inj h
            | inr idx => exact fun _ h => Option.some.inj h
        | inr idx => exact fun _ h => Option.some.inj h
  | _, _, .literal form value => fun _ _ _ => by
      simp only [evalAbs, phrase_eval]
      exact evalLiteral_rel form value
  | _, _, .pair left right => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact ⟨evalAbs_sound left absEnv realEnv henv, evalAbs_sound right absEnv realEnv henv⟩
  | _, _, .projectFirst child => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact (evalAbs_sound child absEnv realEnv henv).1
  | _, _, .projectSecond child => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact (evalAbs_sound child absEnv realEnv henv).2
  | _, _, .inl child => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact evalAbs_sound child absEnv realEnv henv
  | _, _, .inr child => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact evalAbs_sound child absEnv realEnv henv
  | _, _, .valueSumCases (left := leftTy) (right := rightTy) (result := resTy) scrutinee left right =>
      fun absEnv realEnv henv => by
      have hs := evalAbs_sound scrutinee absEnv realEnv henv
      simp only [evalAbs_valueSumCases, phrase_eval]
      cases hsc : evalAbs scrutinee absEnv with
      | top =>
          cases scrutinee.evalV base realEnv with
          | inl u =>
              exact Abs.rel_join_left resTy
                (evalAbs_sound left (Abs.top leftTy, absEnv) (u, realEnv) ⟨Abs.rel_top leftTy u, henv⟩)
          | inr u =>
              exact Abs.rel_join_right resTy
                (evalAbs_sound right (Abs.top rightTy, absEnv) (u, realEnv) ⟨Abs.rel_top rightTy u, henv⟩)
      | inl a =>
          rw [hsc] at hs
          cases hv : scrutinee.evalV base realEnv with
          | inl u =>
              rw [hv] at hs
              exact evalAbs_sound left (a, absEnv) (u, realEnv) ⟨hs, henv⟩
          | inr u => rw [hv] at hs; exact hs.elim
      | inr b =>
          rw [hsc] at hs
          cases hv : scrutinee.evalV base realEnv with
          | inl u => rw [hv] at hs; exact hs.elim
          | inr u =>
              rw [hv] at hs
              exact evalAbs_sound right (b, absEnv) (u, realEnv) ⟨hs, henv⟩
  | _, _, .lam body => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      intro a v hav
      exact evalAbs_sound body (a, absEnv) (v, realEnv) ⟨hav, henv⟩
  | _, _, .app (argument := argTy) function argument => fun absEnv realEnv henv => by
      simp only [evalAbs_app, phrase_eval, Abs.force_eq]
      exact evalAbs_sound function absEnv realEnv henv _ _ (evalAbs_sound argument absEnv realEnv henv)
  | _, _, .ite (result := resTy) condition left right => fun absEnv realEnv henv => by
      have hc := evalAbs_sound condition absEnv realEnv henv
      simp only [evalAbs_ite, phrase_eval]
      cases hcond : evalAbs condition absEnv with
      | none =>
          cases condition.evalV base realEnv with
          | true => exact Abs.rel_join_left resTy (evalAbs_sound left absEnv realEnv henv)
          | false => exact Abs.rel_join_right resTy (evalAbs_sound right absEnv realEnv henv)
      | some b =>
          have eq : condition.evalV base realEnv = b := hc b hcond
          rw [eq]
          cases b with
          | true => exact evalAbs_sound left absEnv realEnv henv
          | false => exact evalAbs_sound right absEnv realEnv henv
  | _, _, .binary op left right => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact evalBinary_rel op (evalAbs_sound left absEnv realEnv henv) (evalAbs_sound right absEnv realEnv henv)
  | _, _, .nullary op => fun _ _ _ => by
      simp only [evalAbs, phrase_eval]
      exact evalNullary_rel op
  | _, _, .unary op child => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact evalUnary_rel op (evalAbs_sound child absEnv realEnv henv)
  | _, _, .reduce op numeric tensor => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact evalReduce_rel op numeric (evalAbs_sound tensor absEnv realEnv henv)
  | _, _, .tabulate body => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      intro idx
      exact evalAbs_sound body (some idx, absEnv) (idx, realEnv) ⟨fun _ h => Option.some.inj h, henv⟩
  | _, _, .tensorIndex tensor index => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact evalTensorIndex_rel (evalAbs_sound tensor absEnv realEnv henv) (evalAbs_sound index absEnv realEnv henv)
  | _, _, .dotGeneral (outShape := outShape) (element := element) _ _ _ _ _ => fun _ _ _ =>
      Abs.rel_top (.tensor outShape element) _
  | _, _, .scatterAdd (targetShape := targetShape) (element := element) _ _ _ _ => fun _ _ _ =>
      Abs.rel_top (.tensor targetShape element) _
  | _, _, .roll (children := children) (fields := fields) (sort := sort) child => fun absEnv realEnv henv => by
      have hc := evalAbs_sound child absEnv realEnv henv
      simp only [evalAbs_roll, phrase_eval]
      cases hopen : absOpenLayer (.data children fields) fields sort (evalAbs child absEnv) with
      | none => exact .top _
      | some layer =>
          obtain ⟨same, hf, hk⟩ := absOpenLayer_rel (.data children fields) fields sort hc hopen
          change AbsTree.Lift _ (.node layer.1 layer.2.1 layer.2.2)
            (.node (Fields.openLayer base (.data children fields) fields sort (child.evalV base realEnv)).1 _ _)
          generalize hreal : Fields.openLayer base (.data children fields) fields sort (child.evalV base realEnv) = ro at same hf hk ⊢
          cases ro with
          | mk rc rp =>
              dsimp only at same hf hk ⊢
              cases same
              exact .node layer.1 hf hk
  | _, _, .unroll (children := children) (fields := fields) (sort := sort) (layer := layer) child same =>
      fun absEnv realEnv henv => by
      have hc := evalAbs_sound child absEnv realEnv henv
      cases same with
      | up eq =>
          subst eq
          simp only [evalAbs_unroll, phrase_eval]
          cases ht : evalAbs child absEnv with
          | top => exact Abs.rel_top _ _
          | node ctor field kids =>
              rw [ht] at hc
              cases hv : child.evalV base realEnv with
              | node vctor vfield vkids =>
                  rw [hv] at hc
                  cases hc with
                  | node _ hf hk =>
                      exact absCloseLayer_rel (.data children fields) fields sort ctor hf hk
  | _, _, .fold (children := children) (fields := fields) (results := results) (sort := sort)
      (result := result) algebra tree same => fun absEnv realEnv henv => by
      have halg := evalAbs_sound algebra absEnv realEnv henv
      have htree := evalAbs_sound tree absEnv realEnv henv
      cases same with
      | up eq =>
          subst eq
          simp only [evalAbs_fold, phrase_eval]
          generalize evalAbs tree absEnv = atree at htree ⊢
          generalize tree.evalV base realEnv = vtree at htree ⊢
          clear tree
          induction htree with
          | top t => exact Abs.rel_top _ _
          | node ctor hf hk ih =>
              simp only [absTree_fold_node, Tree.fold]
              exact absAlgebraAt_rel (fun c => results.getD c .unit) fields
                (fun c => results.getD c .unit) halg _
                (absCloseLayer_rel (fun c => results.getD c .unit) fields _ ctor hf ih)
  | _, _, .argsNil => fun _ _ _ => trivial
  | _, _, .argsCons first rest => fun absEnv realEnv henv => by
      simp only [evalAbs, phrase_eval]
      exact ⟨evalAbs_sound first absEnv realEnv henv, evalAbs_sound rest absEnv realEnv henv⟩
  | _, _, .ret _ => trivial
  | _, _, .prim _ _ => trivial
  | _, _, .lift _ => trivial
  | _, _, .bind _ _ => trivial
  | _, _, .score _ => trivial
  | _, _, .sumCases _ _ _ => trivial
  | _, _, .superpose _ _ => trivial
  | _, _, .mem _ _ => trivial
  | _, _, .memRec _ _ _ _ => trivial
  | _, _, .vmap _ _ => trivial
  | _, _, .thunk _ => fun _ _ _ => trivial
  | _, _, .force _ => trivial
  | _, _, .promote _ => trivial
  | _, _, .fail => trivial
  | _, _, .fix _ _ => trivial
  | _, _, .rankFix _ _ _ _ => trivial
  | _, _, .foldM _ _ _ => trivial
  | _, _, .normalizeTotal _ => trivial

def absCases (budget : Nat) : (ty : Ty) → List (Abs ty)
  | .unit => [()]
  | .bool => if 2 ≤ budget then [some false, some true] else [none]
  | .index shape =>
      let count := shape.foldr Nat.mul 1
      if count ≤ budget then (Shape.enumerate shape).map some else [none]
  | .product left right =>
      let leftCases := absCases budget left
      let rightCases := absCases (budget / max 1 leftCases.length) right
      if leftCases.length * rightCases.length ≤ budget then
        leftCases.flatMap fun a => rightCases.map fun b => (a, b)
      else [Abs.top (.product left right)]
  | .sum left right =>
      let leftCases := absCases budget left
      let rightCases := absCases budget right
      if leftCases.length + rightCases.length ≤ budget then
        leftCases.map .inl ++ rightCases.map .inr
      else if 2 ≤ budget then [.inl (Abs.top left), .inr (Abs.top right)]
      else [AbsSum.top]
  | ty => [Abs.top ty]

theorem exists_mem_absCases (budget : Nat) : (ty : Ty) → (v : ty.denote base) →
    ∃ a ∈ absCases budget ty, Abs.Rel ty a v
  | .unit, _ => ⟨(), List.Mem.head _, trivial⟩
  | .bool, v => by
      simp only [absCases]
      split
      · cases v
        · exact ⟨some false, List.Mem.head _, fun _ h => Option.some.inj h⟩
        · exact ⟨some true, List.Mem.tail _ (List.Mem.head _), fun _ h => Option.some.inj h⟩
      · exact ⟨none, List.Mem.head _, fun _ h => nomatch h⟩
  | .index shape, v => by
      simp only [absCases]
      split
      · exact ⟨some v, List.mem_map.mpr ⟨v, Shape.mem_enumerate shape v, rfl⟩,
          fun _ h => Option.some.inj h⟩
      · exact ⟨none, List.Mem.head _, fun _ h => nomatch h⟩
  | .product left right, v => by
      simp only [absCases]
      split
      · obtain ⟨a, ha, hra⟩ := exists_mem_absCases budget left v.1
        obtain ⟨b, hb, hrb⟩ :=
          exists_mem_absCases (budget / max 1 (absCases budget left).length) right v.2
        exact ⟨(a, b), List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, hra, hrb⟩
      · exact ⟨Abs.top (.product left right), List.Mem.head _, Abs.rel_top _ v⟩
  | .sum left right, v => by
      simp only [absCases]
      split
      · cases v with
        | inl u =>
            obtain ⟨a, ha, hra⟩ := exists_mem_absCases budget left u
            exact ⟨.inl a, List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩), hra⟩
        | inr u =>
            obtain ⟨b, hb, hrb⟩ := exists_mem_absCases budget right u
            exact ⟨.inr b, List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩), hrb⟩
      · split
        · cases v with
          | inl u => exact ⟨.inl (Abs.top left), List.Mem.head _, Abs.rel_top left u⟩
          | inr u => exact ⟨.inr (Abs.top right), List.Mem.tail _ (List.Mem.head _), Abs.rel_top right u⟩
        · exact ⟨AbsSum.top, List.Mem.head _, trivial⟩
  | .atom, v => ⟨Abs.top .atom, List.Mem.head _, Abs.rel_top .atom v⟩
  | .nat, v => ⟨Abs.top .nat, List.Mem.head _, Abs.rel_top .nat v⟩
  | .real d, v => ⟨Abs.top (.real d), List.Mem.head _, Abs.rel_top (.real d) v⟩
  | .arrow a b, v => ⟨Abs.top (.arrow a b), List.Mem.head _, Abs.rel_top (.arrow a b) v⟩
  | .tensor s e, v => ⟨Abs.top (.tensor s e), List.Mem.head _, Abs.rel_top (.tensor s e) v⟩
  | .thunk g r, v => ⟨Abs.top (.thunk g r), List.Mem.head _, Abs.rel_top (.thunk g r) v⟩
  | .data c f s, v => ⟨Abs.top (.data c f s), List.Mem.head _, Abs.rel_top (.data c f s) v⟩

def skipTop : Ty → Bool
  | .unit | .bool => true
  | _ => false

def checkEnvPositive (budget : Nat) : (context : Ctx) → (AbsEnv context → AbsReal) → Bool
  | [], f => (f ()).gtZero
  | ty :: rest, f =>
      if !skipTop ty && (f (AbsEnv.top (ty :: rest))).gtZero then true
      else
        let cases := absCases budget ty
        let subBudget := budget / max 1 cases.length
        cases.all fun a => checkEnvPositive subBudget rest (fun r => f (a, r))

theorem checkEnvPositive_sound (budget : Nat) :
    {context : Ctx} → (f : AbsEnv context → AbsReal) →
    checkEnvPositive budget context f = true →
    (env : Env base context) →
    ∃ absEnv : AbsEnv context, EnvRel context absEnv env ∧ (f absEnv).gtZero = true
  | [], f, h, _ => ⟨(), trivial, h⟩
  | ty :: rest, f, h, env => by
      simp only [checkEnvPositive] at h
      split at h
      next topPos =>
        exact ⟨AbsEnv.top (ty :: rest), envRel_top (ty :: rest) env,
          (Bool.and_eq_true_iff.mp topPos).2⟩
      next =>
        obtain ⟨a, ha, hra⟩ := exists_mem_absCases budget ty env.1
        have hsub : checkEnvPositive (budget / max 1 (absCases budget ty).length) rest
            (fun r => f (a, r)) = true :=
          List.all_eq_true.mp h a ha
        obtain ⟨r, hr, hpos⟩ := checkEnvPositive_sound _ (fun r => f (a, r)) hsub env.2
        exact ⟨(a, r), ⟨hra, hr⟩, hpos⟩

def defaultBudget : Nat := 256

noncomputable def checkValPositive {context : Ctx} (value : Val context (.real .nonneg))
    (budget : Nat := defaultBudget) : Bool :=
  checkEnvPositive budget context (evalAbs value)

@[trust_claim] theorem val_nonzero_of_check {context : Ctx} (value : Val context (.real .nonneg))
    (pure : Pure value) (budget : Nat := defaultBudget)
    (checked : checkValPositive value budget = true) (input : Env base context) :
    value.eval base pure input ≠ NNReal.zero := by
  obtain ⟨absEnv, henv, hpos⟩ := checkEnvPositive_sound budget (evalAbs value) checked input
  have hrel := evalAbs_sound value absEnv input henv
  rw [Phrase.eval_eq_evalV base value pure]
  have hgt : Dedekind.lt Dedekind.zero (value.evalV base input).val := hrel.1 hpos
  intro hzero
  rw [hzero] at hgt
  exact Dedekind.lt_irrefl Dedekind.zero hgt

noncomputable def checkTotalPositive (ops : Enumerate.ListOps.Carrier) {context : Ctx} {ty : Ty}
    (code : Val context (Enumerate.Walk.Accum ops ty)) (budget : Nat := defaultBudget) : Bool :=
  checkValPositive (Runtime.totalCode ops code) budget

@[trust_claim] theorem total_nonzero_of_check (ops : Enumerate.ListOps.Carrier)
    {context : Ctx} {ty : Ty} (total : ty.total = true)
    (code : Val context (Enumerate.Walk.Accum ops ty)) (pure : Pure code)
    (budget : Nat := defaultBudget) (checked : checkTotalPositive ops code budget = true)
    (input : Env base context) :
    (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure) input ≠
      NNReal.zero :=
  val_nonzero_of_check (Runtime.totalCode ops code) (Runtime.totalCode_pure ops total pure)
    budget checked input

noncomputable def checkResultPositive (ops : Enumerate.ListOps.Carrier) {context : Ctx} {ty : Ty}
    {source : Code context .sfin ty} (emitted : Enumerate.Walk.Result ops source)
    (budget : Nat := defaultBudget) : Bool :=
  match emitted with
  | .error _ => true
  | .ok ⟨code, _⟩ => checkTotalPositive ops code budget

/-- Derive an emission for `.promote (Code.normalizeOk source)` given a kernel-checked
positivity certificate, keeping `checkTotalPositive` out of the emitted table's
computational reduction path. -/
def rowsPromoteNormalizeOk (ops : Enumerate.ListOps.Carrier) {context : Ctx} {ty : Ty}
    {source : Code context .sfin ty} (emitted : Enumerate.Walk.Result ops source)
    (checked : checkResultPositive ops emitted = true) :
    Enumerate.Walk.Result ops (.promote (Code.normalizeOk source)) :=
  match emitted, checked with
  | .error err, _ => .error err
  | .ok ⟨code, emits⟩, checked =>
      if total : ty.total = true then
        .ok ⟨_, Normalize.emits_promoteNormalizeOk ops total emits
          (total_nonzero_of_check ops total code emits.pure defaultBudget checked)⟩
      else .error (.notTotal "promote normalizeOk" ty)

noncomputable instance (ops : Enumerate.ListOps.Carrier) {context : Ctx} {ty : Ty}
    {source : Code context .sfin ty} [emitted : Enumerate.Walk.Emitted ops source] :
    Enumerate.Walk.CheckedEmitted ops (.promote (Code.normalizeOk source)) where
  check := checkResultPositive ops emitted.result
  refusal := .outside "promote normalizeOk"
  build holds := rowsPromoteNormalizeOk ops emitted.result holds

end RePPL.Inference.Exact.Inner.Positive

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
