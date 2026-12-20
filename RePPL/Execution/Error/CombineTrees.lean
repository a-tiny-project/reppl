module

public import RePPL.Execution.Error.OrderedTables
public import Probability.Algebra.Sum
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.CombineTrees

open RePPL.Ch RePPL.Ch.Carrier.Domain RePPL.Choir.Binary64 Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

structure Contribution where
  occurrence : Nat
  value : Storage.WideWeight
  ideal : DomainReal
  error : Rat

def Contribution.Sound (contribution : Contribution) : Prop :=
  ValueRelations.ScalarError contribution.error (.pair contribution.value) contribution.ideal

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.decoded
    {actual : ProfileSemantics.RealWords} {ideal : DomainReal} {radius value : Rat}
    (related : ValueRelations.ScalarError radius actual ideal)
    (read : actual.meaning = .finite value) :
    ValueRelations.RealClose radius (selection.ofRat value) ideal := by
  obtain ⟨decoded, represented, close⟩ := related
  have same := Polar.Value.finite.inj (represented.symm.trans read)
  subst decoded
  exact close

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.combine_add
    {left right output : ProfileSemantics.RealWords} {a b first second rounding : Rat}
    {x y : DomainReal} (leftRead : left.meaning = .finite a) (rightRead : right.meaning = .finite b)
    (leftRelated : ValueRelations.ScalarError first left x)
    (rightRelated : ValueRelations.ScalarError second right y)
    (rounded : ValueRelations.ScalarError rounding output (selection.ofRat (a + b))) :
    ValueRelations.ScalarError (rounding + (first + second)) output (Dedekind.add x y) := by
  obtain ⟨value, represented, close⟩ := rounded
  rw [ofRat_add] at close
  exact ⟨value, represented,
    close.trans ((leftRelated.decoded leftRead).add (rightRelated.decoded rightRead))⟩

theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarError.combine_mul
    {left right output : ProfileSemantics.RealWords} {a b first second rounding aBound bBound : Rat}
    {x y : DomainReal} (leftRead : left.meaning = .finite a) (rightRead : right.meaning = .finite b)
    (leftRelated : ValueRelations.ScalarError first left x)
    (rightRelated : ValueRelations.ScalarError second right y) (aNonnegative : 0 ≤ aBound)
    (bNonnegative : 0 ≤ bBound)
    (xBound : le (Probability.Analysis.Real.abs x) (selection.ofRat aBound))
    (yBound : le (Probability.Analysis.Real.abs y) (selection.ofRat bBound))
    (rounded : ValueRelations.ScalarError rounding output (selection.ofRat (a * b))) :
    ValueRelations.ScalarError (rounding + (first * (second + bBound) + aBound * second)) output
      (Dedekind.mul x y) := by
  obtain ⟨value, represented, close⟩ := rounded
  rw [ofRat_mul] at close
  exact ⟨value, represented,
    close.trans ((leftRelated.decoded leftRead).mul (rightRelated.decoded rightRead) aNonnegative
      bNonnegative xBound yBound)⟩

inductive CombineTree : List Contribution → Storage.WideWeight → Rat → Prop where
  | zero {output : Storage.WideWeight} : output.meaning = .finite 0 → CombineTree [] output 0
  | leaf (input : Contribution) : CombineTree [input] input.value input.error
  | add {first second : List Contribution} {left right output : Storage.WideWeight}
      {firstError secondError rounding a b : Rat} :
    CombineTree first left firstError → CombineTree second right secondError →
    left.meaning = .finite a → right.meaning = .finite b →
    ValueRelations.ScalarError rounding (.pair output) (selection.ofRat (a + b)) →
    CombineTree (first ++ second) output (rounding + (firstError + secondError))

@[trust_claim] theorem CombineTree.refines {inputs : List Contribution}
    {output : Storage.WideWeight} {error : Rat} (tree : CombineTree inputs output error)
    (leaves : ∀ input, input ∈ inputs → input.Sound) :
    ValueRelations.ScalarError error (.pair output)
      (additiveLaws.listSum (inputs.map Contribution.ideal)) := by
  induction tree with
  | zero read =>
      have exact := ValueRelations.ScalarError.exact (actual := .pair _) read
      simpa only [List.map_nil, additiveLaws.listSum_nil, ofRat_zero] using exact
  | leaf input =>
      have exact := leaves input (List.mem_singleton_self input)
      change ValueRelations.ScalarError input.error (.pair input.value) input.ideal at exact
      simpa only [List.map_cons, List.map_nil, additiveLaws.listSum_cons, additiveLaws.listSum_nil,
        add_zero] using exact
  | @add first second left right output firstError secondError rounding a b _ _ leftRead rightRead rounded leftIH rightIH =>
      have firstRelated := leftIH (fun input member => leaves input (List.mem_append_left _ member))
      have secondRelated :=
        rightIH (fun input member => leaves input (List.mem_append_right _ member))
      have related := ValueRelations.ScalarError.combine_add (left := .pair left)
        (right := .pair right) leftRead rightRead firstRelated secondRelated rounded
      simpa only [List.map_append, additiveLaws.listSum_append] using related

def NarrowingWitness (input : Storage.WideWeight) (output : UInt64) (error : Rat) : Prop :=
  ∃ decoded : Rat,
    input.meaning = .finite decoded ∧
      ValueRelations.ScalarError error (.scalar output) (selection.ofRat decoded)

@[trust_claim] theorem NarrowingWitness.refines {input : Storage.WideWeight} {output : UInt64}
    {first final : Rat} {ideal : DomainReal} (narrow : NarrowingWitness input output final)
    (related : ValueRelations.ScalarError first (.pair input) ideal) :
    ValueRelations.ScalarError (final + first) (.scalar output) ideal := by
  obtain ⟨decoded, inputRead, value, represented, close⟩ := narrow
  exact ⟨value, represented, close.trans (related.decoded inputRead)⟩

theorem CombineTree.exact {inputs : List Contribution} {output : Storage.WideWeight}
    (tree : CombineTree inputs output 0) (leaves : ∀ input, input ∈ inputs → input.Sound) :
    ∃ decoded : Rat,
      output.meaning = .finite decoded ∧
        additiveLaws.listSum (inputs.map Contribution.ideal) = selection.ofRat decoded :=
  (tree.refines leaves).zero

/-- Higham's accumulation constant `gamma_d(u) = (d * u) / (1 - d * u)`. -/
def highamGamma (depth : Nat) (u : Rat) : Rat :=
  ((depth : Rat) * u) / (1 - (depth : Rat) * u)

private theorem rat_pow_pos {x : Rat} (h : 0 < x) (n : Nat) : 0 < x ^ n :=
  Rat.pow_pos h

private theorem rat_pow_le_one {x : Rat} (nonneg : 0 ≤ x) (leOne : x ≤ 1) :
    ∀ n : Nat, x ^ n ≤ 1
  | 0 => by rw [Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
      rw [Rat.pow_succ]
      have ih := rat_pow_le_one nonneg leOne n
      have step := Rat.mul_le_mul_of_nonneg_left leOne (Rat.pow_nonneg (n := n) nonneg)
      rw [Rat.mul_one] at step
      exact Rat.le_trans step ih

private theorem rat_one_le_pow {x : Rat} (geOne : 1 ≤ x) : ∀ n : Nat, 1 ≤ x ^ n
  | 0 => by rw [Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
      rw [Rat.pow_succ]
      have ih := rat_one_le_pow geOne n
      have step := Rat.mul_le_mul_of_nonneg_left geOne (Rat.le_trans (by decide) ih)
      rw [Rat.mul_one] at step
      exact Rat.le_trans ih step

private theorem rat_pow_antitone_of_le_one {x : Rat} (nonneg : 0 ≤ x) (leOne : x ≤ 1)
    {a b : Nat} (ordered : a ≤ b) : x ^ b ≤ x ^ a := by
  have split : b = a + (b - a) := (Nat.add_sub_of_le ordered).symm
  rw [split]
  induction (b - a) with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, Rat.pow_succ]
      have step := Rat.mul_le_mul_of_nonneg_left leOne (Rat.pow_nonneg (n := a + k) nonneg)
      rw [Rat.mul_one] at step
      exact Rat.le_trans step ih

private theorem rat_pow_monotone_of_one_le {x : Rat} (geOne : 1 ≤ x)
    {a b : Nat} (ordered : a ≤ b) : x ^ a ≤ x ^ b := by
  have split : b = a + (b - a) := (Nat.add_sub_of_le ordered).symm
  rw [split]
  induction (b - a) with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, Rat.pow_succ]
      have nonneg : 0 ≤ x ^ (a + k) := Rat.pow_nonneg (Rat.le_trans (by decide) geOne)
      have step := Rat.mul_le_mul_of_nonneg_left geOne nonneg
      rw [Rat.mul_one] at step
      exact Rat.le_trans ih step

/-- Bernoulli's inequality over `Rat`: `1 - d * u <= (1 - u) ^ d` for `0 <= u <= 1`. -/
@[trust_claim] theorem bernoulli_sub_le_pow {u : Rat} (uNonneg : 0 ≤ u) (uLeOne : u ≤ 1) :
    ∀ depth : Nat, 1 - (depth : Rat) * u ≤ (1 - u) ^ depth
  | 0 => by
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.pow_zero]
      decide +kernel
  | depth + 1 => by
      have ih := bernoulli_sub_le_pow uNonneg uLeOne depth
      have oneSubNonneg : 0 ≤ 1 - u := by grind
      have step := Rat.mul_le_mul_of_nonneg_right ih oneSubNonneg
      have prodNonneg : 0 ≤ (depth : Rat) * u * u :=
        Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg uNonneg) uNonneg
      rw [Rat.pow_succ, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      grind

/-- Higham's upper bound: `(1 + u) ^ d <= 1 + gamma_d(u)` whenever `0 <= u` and `d * u < 1`. -/
@[trust_claim] theorem pow_add_le_one_add_highamGamma {u : Rat} {depth : Nat}
    (uNonneg : 0 ≤ u) (small : (depth : Rat) * u < 1) :
    (1 + u) ^ depth ≤ 1 + highamGamma depth u := by
  cases depth with
  | zero =>
      unfold highamGamma
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.pow_zero]
      decide +kernel
  | succ k =>
      have oneLe : (1 : Rat) ≤ ((k + 1 : Nat) : Rat) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have uLtOne : u < 1 := by
        have h := Rat.mul_le_mul_of_nonneg_right oneLe uNonneg
        rw [Rat.one_mul] at h
        grind
      have uLeOne : u ≤ 1 := Rat.le_of_lt uLtOne
      have bern := bernoulli_sub_le_pow uNonneg uLeOne (k + 1)
      have oneSubDuPos : 0 < 1 - ((k + 1 : Nat) : Rat) * u := by grind
      have prodLeOne : ∀ n : Nat, (1 + u) ^ n * (1 - u) ^ n ≤ 1 := by
        intro n
        induction n with
        | zero => simp [Rat.pow_zero]
        | succ m ih =>
            rw [Rat.pow_succ, Rat.pow_succ]
            have pairLe : (1 + u) * (1 - u) ≤ 1 := by
              have sq := Rat.mul_nonneg uNonneg uNonneg
              grind
            have nonnegProd : 0 ≤ (1 + u) ^ m * (1 - u) ^ m :=
              Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (Rat.pow_nonneg (by grind))
            have eq : (1 + u) ^ m * (1 + u) * ((1 - u) ^ m * (1 - u)) =
                ((1 + u) ^ m * (1 - u) ^ m) * ((1 + u) * (1 - u)) := by grind
            rw [eq]
            have step := Rat.mul_le_mul_of_nonneg_left pairLe nonnegProd
            rw [Rat.mul_one] at step
            exact Rat.le_trans step ih
      have scaled : (1 + u) ^ (k + 1) * (1 - ((k + 1 : Nat) : Rat) * u) ≤ 1 :=
        Rat.le_trans
          (Rat.mul_le_mul_of_nonneg_left bern (Rat.pow_nonneg (by grind)))
          (prodLeOne (k + 1))
      have eqGamma : 1 + highamGamma (k + 1) u = 1 / (1 - ((k + 1 : Nat) : Rat) * u) := by
        unfold highamGamma
        rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        have cancel := Rat.mul_inv_cancel (1 - ((k + 1 : Nat) : Rat) * u)
          (Rat.ne_of_gt oneSubDuPos)
        grind
      rw [eqGamma]
      exact (Probability.Analysis.Enclosure.le_div_iff_mul_le oneSubDuPos).mpr scaled

/-- Symmetric Higham lower bound: `1 - gamma_d(u) <= (1 - u) ^ d` whenever `0 <= u`
and `d * u < 1`. -/
@[trust_claim] theorem one_sub_highamGamma_le_pow_sub {u : Rat} {depth : Nat}
    (uNonneg : 0 ≤ u) (small : (depth : Rat) * u < 1) :
    1 - highamGamma depth u ≤ (1 - u) ^ depth := by
  cases depth with
  | zero =>
      unfold highamGamma
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.pow_zero]
      decide +kernel
  | succ k =>
      have oneLe : (1 : Rat) ≤ ((k + 1 : Nat) : Rat) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have uLeDu : u ≤ ((k + 1 : Nat) : Rat) * u := by
        have h := Rat.mul_le_mul_of_nonneg_right oneLe uNonneg
        rwa [Rat.one_mul] at h
      have bern := bernoulli_sub_le_pow uNonneg (by grind) (k + 1)
      have duNonneg : 0 ≤ ((k + 1 : Nat) : Rat) * u :=
        Rat.mul_nonneg Rat.natCast_nonneg uNonneg
      have oneSubDuPos : 0 < 1 - ((k + 1 : Nat) : Rat) * u := by grind
      have duLeGamma : ((k + 1 : Nat) : Rat) * u ≤ highamGamma (k + 1) u := by
        unfold highamGamma
        apply (Probability.Analysis.Enclosure.le_div_iff_mul_le oneSubDuPos).mpr
        have h := Rat.mul_le_mul_of_nonneg_left (show 1 - ((k + 1 : Nat) : Rat) * u ≤ 1 by grind)
          duNonneg
        simpa only [Rat.mul_one] using h
      grind

/-- Scale-invariant multiplicative product refinement for profile real words (`WideWeight`). -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarRatioError.combine_mul
    {left right output : ProfileSemantics.RealWords} {a b lo1 hi1 lo2 hi2 rLo rHi : Rat}
    {x y : DomainReal} (leftRead : left.meaning = .finite a) (rightRead : right.meaning = .finite b)
    (leftRelated : ValueRelations.ScalarRatioError lo1 hi1 left x)
    (rightRelated : ValueRelations.ScalarRatioError lo2 hi2 right y)
    (rounded : ValueRelations.ScalarRatioError rLo rHi output (selection.ofRat (a * b))) :
    ValueRelations.ScalarRatioError (rLo * (lo1 * lo2)) (rHi * (hi1 * hi2)) output
      (Dedekind.mul x y) := by
  obtain ⟨value, represented, close⟩ := rounded
  rw [ofRat_mul] at close
  exact ⟨value, represented,
    close.trans ((leftRelated.decoded leftRead).mul (rightRelated.decoded rightRead))⟩

/-- Scale-invariant nonnegative addition refinement for profile real words (`WideWeight`). -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarRatioError.combine_add
    {left right output : ProfileSemantics.RealWords} {a b lo1 hi1 lo2 hi2 rLo rHi : Rat}
    {x y : DomainReal} (leftRead : left.meaning = .finite a) (rightRead : right.meaning = .finite b)
    (leftRelated : ValueRelations.ScalarRatioError lo1 hi1 left x)
    (rightRelated : ValueRelations.ScalarRatioError lo2 hi2 right y)
    (rounded : ValueRelations.ScalarRatioError rLo rHi output (selection.ofRat (a + b))) :
    ValueRelations.ScalarRatioError (rLo * min lo1 lo2) (rHi * max hi1 hi2) output
      (Dedekind.add x y) := by
  obtain ⟨value, represented, close⟩ := rounded
  rw [ofRat_add] at close
  exact ⟨value, represented,
    close.trans ((leftRelated.decoded leftRead).add (rightRelated.decoded rightRead))⟩

/-- Scale-invariant log-ratio product refinement for profile real words (`WideWeight`). -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarLogError.combine_mul
    {left right output : ProfileSemantics.RealWords} {a b r1 r2 rRound : Rat}
    {x y : DomainReal} (leftRead : left.meaning = .finite a) (rightRead : right.meaning = .finite b)
    (leftRelated : ValueRelations.ScalarLogError r1 left x)
    (rightRelated : ValueRelations.ScalarLogError r2 right y)
    (rounded : ValueRelations.ScalarLogError rRound output (selection.ofRat (a * b))) :
    ValueRelations.ScalarLogError (rRound + (r1 + r2)) output (Dedekind.mul x y) := by
  obtain ⟨value, represented, close⟩ := rounded
  rw [ofRat_mul] at close
  exact ⟨value, represented,
    close.trans ((leftRelated.decoded leftRead).mul (rightRelated.decoded rightRead))⟩

/-- Scale-invariant nonnegative log-ratio addition refinement for profile real words. -/
@[trust_claim] theorem _root_.RePPL.Execution.Error.ValueRelations.ScalarLogError.combine_add
    {left right output : ProfileSemantics.RealWords} {a b r1 r2 rRound : Rat}
    {x y : DomainReal} (leftRead : left.meaning = .finite a) (rightRead : right.meaning = .finite b)
    (leftRelated : ValueRelations.ScalarLogError r1 left x)
    (rightRelated : ValueRelations.ScalarLogError r2 right y)
    (rounded : ValueRelations.ScalarLogError rRound output (selection.ofRat (a + b))) :
    ValueRelations.ScalarLogError (rRound + max r1 r2) output (Dedekind.add x y) := by
  obtain ⟨value, represented, close⟩ := rounded
  rw [ofRat_add] at close
  exact ⟨value, represented,
    close.trans ((leftRelated.decoded leftRead).add (rightRelated.decoded rightRead))⟩

/-- Product of a list of ideal reals (used for `score` chains). -/
noncomputable def listProd : List DomainReal → DomainReal
  | [] => one
  | head :: tail => Dedekind.mul head (listProd tail)

theorem listProd_nil : listProd [] = one := rfl

theorem listProd_cons (head : DomainReal) (tail : List DomainReal) :
    listProd (head :: tail) = Dedekind.mul head (listProd tail) := rfl

theorem listProd_append (first second : List DomainReal) :
    listProd (first ++ second) = Dedekind.mul (listProd first) (listProd second) := by
  induction first with
  | nil => simp [listProd, one_mul]
  | cons head tail ih =>
      simp only [List.cons_append, listProd, ih, mul_assoc]

/-- Nonnegative leaf contribution with rational multiplicative error bounds `[lo, hi]`. -/
structure RatioContribution where
  occurrence : Nat
  value : Storage.WideWeight
  ideal : DomainReal
  lo : Rat
  hi : Rat

def RatioContribution.Sound (contribution : RatioContribution) : Prop :=
  ValueRelations.ScalarRatioError contribution.lo contribution.hi
    (.pair contribution.value) contribution.ideal

/-- Nonnegative leaf contribution with symmetric log-ratio error radius. -/
structure LogContribution where
  occurrence : Nat
  value : Storage.WideWeight
  ideal : DomainReal
  radius : Rat

def LogContribution.Sound (contribution : LogContribution) : Prop :=
  ValueRelations.ScalarLogError contribution.radius (.pair contribution.value) contribution.ideal

/-- Sequential `score` product chain over `WideWeight` tracking rational relative bounds. -/
inductive RatioScoreChain : List RatioContribution → Storage.WideWeight → Rat → Rat → Prop where
  | one {output : Storage.WideWeight} :
    output.meaning = .finite 1 → RatioScoreChain [] output 1 1
  | step {factors : List RatioContribution} {acc output : Storage.WideWeight}
      {accLo accHi rLo rHi a b : Rat} (factor : RatioContribution) :
    RatioScoreChain factors acc accLo accHi →
    factor.value.meaning = .finite a → acc.meaning = .finite b →
    ValueRelations.ScalarRatioError rLo rHi (.pair output) (selection.ofRat (a * b)) →
    RatioScoreChain (factor :: factors) output
      (rLo * (factor.lo * accLo)) (rHi * (factor.hi * accHi))

@[trust_claim] theorem RatioScoreChain.refines {factors : List RatioContribution}
    {output : Storage.WideWeight} {lo hi : Rat}
    (chain : RatioScoreChain factors output lo hi)
    (sound : ∀ factor, factor ∈ factors → factor.Sound) :
    ValueRelations.ScalarRatioError lo hi (.pair output)
      (listProd (factors.map RatioContribution.ideal)) := by
  induction chain with
  | one read =>
      have exact := ValueRelations.ScalarRatioError.exact (actual := .pair _) read (by decide)
      simpa only [List.map_nil, listProd_nil, ofRat_one] using exact
  | @step factors acc output accLo accHi rLo rHi a b factor _ factorRead accRead rounded ih =>
      have factorSound := sound factor (List.mem_cons_self ..)
      have tailSound := ih (fun f hf => sound f (List.mem_cons_of_mem _ hf))
      exact ValueRelations.ScalarRatioError.combine_mul (left := .pair factor.value)
        (right := .pair acc) factorRead accRead factorSound tailSound rounded

/-- Sequential `score` product chain over `WideWeight` tracking additive log-space error. -/
inductive LogScoreChain : List LogContribution → Storage.WideWeight → Rat → Prop where
  | one {output : Storage.WideWeight} :
    output.meaning = .finite 1 → LogScoreChain [] output 0
  | step {factors : List LogContribution} {acc output : Storage.WideWeight}
      {accRadius rRound a b : Rat} (factor : LogContribution) :
    LogScoreChain factors acc accRadius →
    factor.value.meaning = .finite a → acc.meaning = .finite b →
    ValueRelations.ScalarLogError rRound (.pair output) (selection.ofRat (a * b)) →
    LogScoreChain (factor :: factors) output (rRound + (factor.radius + accRadius))

@[trust_claim] theorem LogScoreChain.refines {factors : List LogContribution}
    {output : Storage.WideWeight} {radius : Rat}
    (chain : LogScoreChain factors output radius)
    (sound : ∀ factor, factor ∈ factors → factor.Sound) :
    ValueRelations.ScalarLogError radius (.pair output)
      (listProd (factors.map LogContribution.ideal)) := by
  induction chain with
  | one read =>
      have exact := ValueRelations.ScalarLogError.exact (actual := .pair _) read (by decide)
      simpa only [List.map_nil, listProd_nil, ofRat_one] using exact
  | @step factors acc output accRadius rRound a b factor _ factorRead accRead rounded ih =>
      have factorSound := sound factor (List.mem_cons_self ..)
      have tailSound := ih (fun f hf => sound f (List.mem_cons_of_mem _ hf))
      exact ValueRelations.ScalarLogError.combine_mul (left := .pair factor.value)
        (right := .pair acc) factorRead accRead factorSound tailSound rounded

/-- Uniform-step `score` chain over `WideWeight`: each step multiplies by a nonnegative factor
within `LogClose factorEps` with wide-weight product rounding within `LogClose roundEps`,
producing total log-error `n * (roundEps + factorEps)` independent of weight scale. -/
inductive UniformLogScoreChain (factorEps roundEps : Rat) :
    List LogContribution → Storage.WideWeight → Prop where
  | one {output : Storage.WideWeight} :
    output.meaning = .finite 1 → UniformLogScoreChain factorEps roundEps [] output
  | step {factors : List LogContribution} {acc output : Storage.WideWeight} {a b : Rat}
      (factor : LogContribution) :
    UniformLogScoreChain factorEps roundEps factors acc →
    factor.value.meaning = .finite a → acc.meaning = .finite b →
    ValueRelations.ScalarLogError roundEps (.pair output) (selection.ofRat (a * b)) →
    UniformLogScoreChain factorEps roundEps (factor :: factors) output

@[trust_claim] theorem UniformLogScoreChain.refines {factorEps roundEps : Rat}
    {factors : List LogContribution} {output : Storage.WideWeight}
    (chain : UniformLogScoreChain factorEps roundEps factors output)
    (sound : ∀ factor, factor ∈ factors →
      ValueRelations.ScalarLogError factorEps (.pair factor.value) factor.ideal) :
    ValueRelations.ScalarLogError ((factors.length : Rat) * (roundEps + factorEps)) (.pair output)
      (listProd (factors.map LogContribution.ideal)) := by
  induction chain with
  | one read =>
      have exact := ValueRelations.ScalarLogError.exact (actual := .pair _) read (by decide)
      simpa only [List.length_nil, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul,
        List.map_nil, listProd_nil, ofRat_one] using exact
  | @step factors acc output a b factor _ factorRead accRead rounded ih =>
      have factorSound := sound factor (List.mem_cons_self ..)
      have tailSound := ih (fun f hf => sound f (List.mem_cons_of_mem _ hf))
      have combined := ValueRelations.ScalarLogError.combine_mul (left := .pair factor.value)
        (right := .pair acc) factorRead accRead factorSound tailSound rounded
      have radiusEq : roundEps + (factorEps + (factors.length : Rat) * (roundEps + factorEps)) =
          (((factor :: factors).length : Nat) : Rat) * (roundEps + factorEps) := by
        simp only [List.length_cons, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
        grind
      rwa [radiusEq] at combined

/-- Nonnegative reduction tree over `WideWeight` tracking rational relative bounds `[lo, hi]`. -/
inductive RatioCombineTree : List RatioContribution → Storage.WideWeight → Rat → Rat → Prop where
  | zero {output : Storage.WideWeight} :
    output.meaning = .finite 0 → RatioCombineTree [] output 1 1
  | leaf (input : RatioContribution) :
    RatioCombineTree [input] input.value input.lo input.hi
  | add {first second : List RatioContribution} {left right output : Storage.WideWeight}
      {lo1 hi1 lo2 hi2 rLo rHi a b : Rat} :
    RatioCombineTree first left lo1 hi1 → RatioCombineTree second right lo2 hi2 →
    left.meaning = .finite a → right.meaning = .finite b →
    ValueRelations.ScalarRatioError rLo rHi (.pair output) (selection.ofRat (a + b)) →
    RatioCombineTree (first ++ second) output (rLo * min lo1 lo2) (rHi * max hi1 hi2)

@[trust_claim] theorem RatioCombineTree.refines {inputs : List RatioContribution}
    {output : Storage.WideWeight} {lo hi : Rat}
    (tree : RatioCombineTree inputs output lo hi)
    (leaves : ∀ input, input ∈ inputs → input.Sound) :
    ValueRelations.ScalarRatioError lo hi (.pair output)
      (additiveLaws.listSum (inputs.map RatioContribution.ideal)) := by
  induction tree with
  | zero read =>
      have exact := ValueRelations.ScalarRatioError.exact (actual := .pair _) read (by decide)
      simpa only [List.map_nil, additiveLaws.listSum_nil, ofRat_zero] using exact
  | leaf input =>
      have exact := leaves input (List.mem_singleton_self input)
      change ValueRelations.ScalarRatioError input.lo input.hi (.pair input.value) input.ideal at exact
      simpa only [List.map_cons, List.map_nil, additiveLaws.listSum_cons, additiveLaws.listSum_nil,
        add_zero] using exact
  | @add first second left right output lo1 hi1 lo2 hi2 rLo rHi a b _ _ leftRead rightRead rounded leftIH rightIH =>
      have firstRelated := leftIH (fun input member => leaves input (List.mem_append_left _ member))
      have secondRelated :=
        rightIH (fun input member => leaves input (List.mem_append_right _ member))
      have related := ValueRelations.ScalarRatioError.combine_add (left := .pair left)
        (right := .pair right) leftRead rightRead firstRelated secondRelated rounded
      simpa only [List.map_append, additiveLaws.listSum_append] using related

/-- Depth-indexed nonnegative reduction tree over `WideWeight` with uniform per-addition
relative rounding `[rLo, rHi]`. -/
inductive DepthRatioCombineTree (rLo rHi : Rat) :
    Nat → List RatioContribution → Storage.WideWeight → Prop where
  | zero {output : Storage.WideWeight} :
    output.meaning = .finite 0 → DepthRatioCombineTree rLo rHi 0 [] output
  | leaf (input : RatioContribution) :
    DepthRatioCombineTree rLo rHi 0 [input] input.value
  | add {d1 d2 : Nat} {first second : List RatioContribution}
      {left right output : Storage.WideWeight} {a b : Rat} :
    DepthRatioCombineTree rLo rHi d1 first left →
    DepthRatioCombineTree rLo rHi d2 second right →
    left.meaning = .finite a → right.meaning = .finite b →
    ValueRelations.ScalarRatioError rLo rHi (.pair output) (selection.ofRat (a + b)) →
    DepthRatioCombineTree rLo rHi (max d1 d2 + 1) (first ++ second) output

/-- Nonnegative `CombineTree` depth theorem: if every leaf satisfies `[leafLo, leafHi]` and
each internal addition rounds within `[rLo, rHi]`, then the entire tree sum satisfies
`[rLo ^ depth * leafLo, rHi ^ depth * leafHi]`, independent of leaf count and scale. -/
@[trust_claim] theorem DepthRatioCombineTree.refines {rLo rHi leafLo leafHi : Rat}
    {depth : Nat} {inputs : List RatioContribution} {output : Storage.WideWeight}
    (tree : DepthRatioCombineTree rLo rHi depth inputs output)
    (rLoPos : 0 < rLo) (rLoLeOne : rLo ≤ 1) (rHiGeOne : 1 ≤ rHi)
    (leafLoPos : 0 < leafLo) (leafLoLeOne : leafLo ≤ 1) (leafHiGeOne : 1 ≤ leafHi)
    (leaves : ∀ input, input ∈ inputs →
      ValueRelations.ScalarRatioError leafLo leafHi (.pair input.value) input.ideal) :
    ValueRelations.ScalarRatioError (rLo ^ depth * leafLo) (rHi ^ depth * leafHi) (.pair output)
      (additiveLaws.listSum (inputs.map RatioContribution.ideal)) := by
  induction tree with
  | zero read =>
      have exact := ValueRelations.ScalarRatioError.exact (actual := .pair _) read (by decide)
      have widened := exact.mono leafLoPos leafLoLeOne leafHiGeOne
      simpa only [Rat.pow_zero, Rat.one_mul, List.map_nil, additiveLaws.listSum_nil,
        ofRat_zero] using widened
  | leaf input =>
      have exact := leaves input (List.mem_singleton_self input)
      simpa only [Rat.pow_zero, Rat.one_mul, List.map_cons, List.map_nil,
        additiveLaws.listSum_cons, additiveLaws.listSum_nil, add_zero] using exact
  | @add d1 d2 first second left right output a b _ _ leftRead rightRead rounded leftIH rightIH =>
      let d := max d1 d2
      have firstRelated := leftIH (fun input member => leaves input (List.mem_append_left _ member))
      have secondRelated :=
        rightIH (fun input member => leaves input (List.mem_append_right _ member))
      have rLoNonneg : 0 ≤ rLo := Rat.le_of_lt rLoPos
      have dLoPos : 0 < rLo ^ d * leafLo := Rat.mul_pos (rat_pow_pos rLoPos d) leafLoPos
      have firstWidened := firstRelated.mono dLoPos
        (Rat.mul_le_mul_of_nonneg_right
          (rat_pow_antitone_of_le_one rLoNonneg rLoLeOne (Nat.le_max_left d1 d2))
          (Rat.le_of_lt leafLoPos))
        (Rat.mul_le_mul_of_nonneg_right
          (rat_pow_monotone_of_one_le rHiGeOne (Nat.le_max_left d1 d2))
          (Rat.le_trans (by decide) leafHiGeOne))
      have secondWidened := secondRelated.mono dLoPos
        (Rat.mul_le_mul_of_nonneg_right
          (rat_pow_antitone_of_le_one rLoNonneg rLoLeOne (Nat.le_max_right d1 d2))
          (Rat.le_of_lt leafLoPos))
        (Rat.mul_le_mul_of_nonneg_right
          (rat_pow_monotone_of_one_le rHiGeOne (Nat.le_max_right d1 d2))
          (Rat.le_trans (by decide) leafHiGeOne))
      have combined := ValueRelations.ScalarRatioError.combine_add (left := .pair left)
        (right := .pair right) leftRead rightRead firstWidened secondWidened rounded
      have minEq : min (rLo ^ d * leafLo) (rLo ^ d * leafLo) = rLo ^ d * leafLo := by
        show (if rLo ^ d * leafLo ≤ rLo ^ d * leafLo then _ else _) = _; split <;> rfl
      have maxEq : max (rHi ^ d * leafHi) (rHi ^ d * leafHi) = rHi ^ d * leafHi := by
        show (if rHi ^ d * leafHi ≤ rHi ^ d * leafHi then _ else _) = _; split <;> rfl
      have loPow : rLo * (rLo ^ d * leafLo) = rLo ^ (d + 1) * leafLo := by
        rw [Rat.pow_succ]; grind
      have hiPow : rHi * (rHi ^ d * leafHi) = rHi ^ (d + 1) * leafHi := by
        rw [Rat.pow_succ]; grind
      rw [minEq, maxEq, loPow, hiPow] at combined
      simpa only [List.map_append, additiveLaws.listSum_append] using combined

/-- Higham `(1 ± gamma_depth)` corollary for `DepthRatioCombineTree` with per-add
relative rounding `1 ± u`. -/
@[trust_claim] theorem DepthRatioCombineTree.refines_highamGamma {u leafLo leafHi : Rat}
    {depth : Nat} {inputs : List RatioContribution} {output : Storage.WideWeight}
    (tree : DepthRatioCombineTree (1 - u) (1 + u) depth inputs output)
    (uNonneg : 0 ≤ u) (uLtOne : u < 1) (small : 2 * ((depth : Rat) * u) < 1)
    (leafLoPos : 0 < leafLo) (leafLoLeOne : leafLo ≤ 1) (leafHiGeOne : 1 ≤ leafHi)
    (leaves : ∀ input, input ∈ inputs →
      ValueRelations.ScalarRatioError leafLo leafHi (.pair input.value) input.ideal) :
    ValueRelations.ScalarRatioError
      ((1 - highamGamma depth u) * leafLo) ((1 + highamGamma depth u) * leafHi)
      (.pair output) (additiveLaws.listSum (inputs.map RatioContribution.ideal)) := by
  have duNonneg : 0 ≤ (depth : Rat) * u := Rat.mul_nonneg Rat.natCast_nonneg uNonneg
  have duLtOne : (depth : Rat) * u < 1 := by grind
  have gammaLtOne : highamGamma depth u < 1 := by
    unfold highamGamma
    apply (Rat.div_lt_iff (by grind : 0 < 1 - (depth : Rat) * u)).mpr
    grind
  have loPos : 0 < (1 - highamGamma depth u) * leafLo :=
    Rat.mul_pos (by grind) leafLoPos
  have base := tree.refines (by grind) (by grind) (by grind) leafLoPos leafLoLeOne leafHiGeOne leaves
  exact base.mono loPos
    (Rat.mul_le_mul_of_nonneg_right (one_sub_highamGamma_le_pow_sub uNonneg duLtOne)
      (Rat.le_of_lt leafLoPos))
    (Rat.mul_le_mul_of_nonneg_right (pow_add_le_one_add_highamGamma uNonneg duLtOne)
      (Rat.le_trans (by decide) leafHiGeOne))

/-- Depth-indexed nonnegative reduction tree over `WideWeight` in log-ratio mode. -/
inductive DepthLogCombineTree (addEps : Rat) :
    Nat → List LogContribution → Storage.WideWeight → Prop where
  | zero {output : Storage.WideWeight} :
    output.meaning = .finite 0 → DepthLogCombineTree addEps 0 [] output
  | leaf (input : LogContribution) :
    DepthLogCombineTree addEps 0 [input] input.value
  | add {d1 d2 : Nat} {first second : List LogContribution}
      {left right output : Storage.WideWeight} {a b : Rat} :
    DepthLogCombineTree addEps d1 first left →
    DepthLogCombineTree addEps d2 second right →
    left.meaning = .finite a → right.meaning = .finite b →
    ValueRelations.ScalarLogError addEps (.pair output) (selection.ofRat (a + b)) →
    DepthLogCombineTree addEps (max d1 d2 + 1) (first ++ second) output

@[trust_claim] theorem DepthLogCombineTree.refines {addEps leafEps : Rat}
    {depth : Nat} {inputs : List LogContribution} {output : Storage.WideWeight}
    (tree : DepthLogCombineTree addEps depth inputs output)
    (addNonneg : 0 ≤ addEps) (leafNonneg : 0 ≤ leafEps)
    (leaves : ∀ input, input ∈ inputs →
      ValueRelations.ScalarLogError leafEps (.pair input.value) input.ideal) :
    ValueRelations.ScalarLogError ((depth : Rat) * addEps + leafEps) (.pair output)
      (additiveLaws.listSum (inputs.map LogContribution.ideal)) := by
  induction tree with
  | zero read =>
      have exact := ValueRelations.ScalarLogError.exact (actual := .pair _) read (by decide)
      have widened := exact.mono leafNonneg
      simpa only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_add,
        List.map_nil, additiveLaws.listSum_nil, ofRat_zero] using widened
  | leaf input =>
      have exact := leaves input (List.mem_singleton_self input)
      simpa only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.zero_add,
        List.map_cons, List.map_nil, additiveLaws.listSum_cons, additiveLaws.listSum_nil,
        add_zero] using exact
  | @add d1 d2 first second left right output a b _ _ leftRead rightRead rounded leftIH rightIH =>
      let d := max d1 d2
      have firstRelated := leftIH (fun input member => leaves input (List.mem_append_left _ member))
      have secondRelated :=
        rightIH (fun input member => leaves input (List.mem_append_right _ member))
      have firstWidened := firstRelated.mono (larger := (d : Rat) * addEps + leafEps) (by
        have h : (d1 : Rat) ≤ (d : Rat) := by exact_mod_cast Nat.le_max_left d1 d2
        have s := Rat.mul_le_mul_of_nonneg_right h addNonneg
        grind)
      have secondWidened := secondRelated.mono (larger := (d : Rat) * addEps + leafEps) (by
        have h : (d2 : Rat) ≤ (d : Rat) := by exact_mod_cast Nat.le_max_right d1 d2
        have s := Rat.mul_le_mul_of_nonneg_right h addNonneg
        grind)
      have combined := ValueRelations.ScalarLogError.combine_add (left := .pair left)
        (right := .pair right) leftRead rightRead firstWidened secondWidened rounded
      have maxEq : max ((d : Rat) * addEps + leafEps) ((d : Rat) * addEps + leafEps) =
          (d : Rat) * addEps + leafEps := by
        show (if (d : Rat) * addEps + leafEps ≤ (d : Rat) * addEps + leafEps then _ else _) = _
        split <;> rfl
      have radEq : addEps + ((d : Rat) * addEps + leafEps) =
          (((d + 1 : Nat) : Rat)) * addEps + leafEps := by
        rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
        grind
      rw [maxEq, radEq] at combined
      simpa only [List.map_append, additiveLaws.listSum_append] using combined

/-- Relative-error boundary narrowing witness from `WideWeight` to scalar `UInt64`. -/
def RatioNarrowingWitness (input : Storage.WideWeight) (output : UInt64) (lo hi : Rat) : Prop :=
  ∃ decoded : Rat,
    input.meaning = .finite decoded ∧
      ValueRelations.ScalarRatioError lo hi (.scalar output) (selection.ofRat decoded)

@[trust_claim] theorem RatioNarrowingWitness.refines {input : Storage.WideWeight} {output : UInt64}
    {lo1 hi1 lo2 hi2 : Rat} {ideal : DomainReal}
    (narrow : RatioNarrowingWitness input output lo2 hi2)
    (related : ValueRelations.ScalarRatioError lo1 hi1 (.pair input) ideal) :
    ValueRelations.ScalarRatioError (lo2 * lo1) (hi2 * hi1) (.scalar output) ideal := by
  obtain ⟨decoded, inputRead, value, represented, close⟩ := narrow
  exact ⟨value, represented, close.trans (related.decoded inputRead)⟩

/-- Log-ratio boundary narrowing witness from `WideWeight` to scalar `UInt64`. -/
def LogNarrowingWitness (input : Storage.WideWeight) (output : UInt64) (radius : Rat) : Prop :=
  ∃ decoded : Rat,
    input.meaning = .finite decoded ∧
      ValueRelations.ScalarLogError radius (.scalar output) (selection.ofRat decoded)

@[trust_claim] theorem LogNarrowingWitness.refines {input : Storage.WideWeight} {output : UInt64}
    {first final : Rat} {ideal : DomainReal}
    (narrow : LogNarrowingWitness input output final)
    (related : ValueRelations.ScalarLogError first (.pair input) ideal) :
    ValueRelations.ScalarLogError (final + first) (.scalar output) ideal := by
  obtain ⟨decoded, inputRead, value, represented, close⟩ := narrow
  exact ⟨value, represented, close.trans (related.decoded inputRead)⟩

end RePPL.Execution.Error.CombineTrees
