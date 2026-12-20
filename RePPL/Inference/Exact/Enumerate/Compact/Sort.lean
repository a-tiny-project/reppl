module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Syntax.Binding.Share
public import RePPL.Ch.Surface.Derived.Index
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Carrier.Base
public import RePPL.Inference.Exact.RuntimeTable
public import RePPL.Inference.Exact.Enumerate.Merged
public import RePPL.Inference.Exact.Enumerate.Universe
public import RePPL.Inference.Exact.Enumerate.ListOps

@[expose] public section

/-! # Alternating bottom-up merge-sort compaction for finite runtime tables

Compacts a `RuntimeTable.Entries ty` in `O(N log D)` time and `O(N log D)`
cons-cell allocations whenever `ty` admits a first-order strict total order
(`keyOrder?`). Every fold operates strictly over non-branching `List` values
with first-order states and zero heap closures, preserving `RuntimeTable.measure`,
zero-weight rows, key uniqueness (`Nodup`), and support cardinality bounds. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Compact.Sort

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Surface.Derived
open Probability.Measure Probability.Real

private theorem total_bool : Ty.bool.total = true := rfl
private theorem total_unit : Ty.unit.total = true := rfl
private theorem total_nnreal : (Ty.real .nonneg).total = true := rfl

private theorem total_list {element : Ty} (h : element.total = true) :
    (Ty.list element).total = true :=
  (List.Denote.total_eq element).trans h

private theorem listFields_total {element : Ty} (h : element.total = true) :
    (Ty.list.fields element).total = true :=
  total_list h

private theorem total_product {A B : Ty} (a : A.total = true) (b : B.total = true) :
    (Ty.product A B).total = true :=
  Bool.and_eq_true_iff.mpr ⟨a, b⟩

private theorem total_sum {A B : Ty} (a : A.total = true) (b : B.total = true) :
    (Ty.sum A B).total = true :=
  Bool.and_eq_true_iff.mpr ⟨a, b⟩

private theorem total_arrow {A B : Ty} (a : A.total = true) (b : B.total = true) :
    (Ty.arrow A B).total = true :=
  Bool.and_eq_true_iff.mpr ⟨a, b⟩

private theorem consValue_admitted {context : Ctx} {element : Ty} (head : Val context element)
    (tail : Val context (.list element)) :
    (List.consValue head tail).admitted = (head.admitted && tail.admitted) :=
  Bool.eq_iff_iff.mpr
    ((List.consValue_pure_iff head tail).trans Bool.and_eq_true_iff.symm)

private theorem viewValue_admitted {context : Ctx} {element : Ty}
    (values : Val context (.list element)) :
    (List.viewValue values).admitted = values.admitted :=
  Bool.eq_iff_iff.mpr (List.viewValue_pure_iff values)

def bind2 {context : Ctx} {A B C : Ty} (a : Val context A) (b : Val context B)
    (body : Val (B :: A :: context) C) : Val context C :=
  let applyBoth : context ⊢ A → B → C := ch% fun left right => body left right
  ch% applyBoth a b

private theorem bind2_pure {context : Ctx} {A B C : Ty}
    (aTotal : A.total = true) (bTotal : B.total = true) (cTotal : C.total = true)
    {a : Val context A} {b : Val context B} {body : Val (B :: A :: context) C}
    (aPure : Syntax.Core.Pure a) (bPure : Syntax.Core.Pure b) (bodyPure : Syntax.Core.Pure body) :
    Syntax.Core.Pure (bind2 a b body) := by
  simp only [Syntax.Core.Pure] at aPure bPure bodyPure ⊢
  simp [bind2, Phrase.admitted, Ty.total, aTotal, bTotal, cTotal, aPure, bPure, bodyPure]

private theorem bind2_eval {context : Ctx} {A B C : Ty}
    (aTotal : A.total = true) (bTotal : B.total = true) (cTotal : C.total = true)
    {a : Val context A} {b : Val context B} {body : Val (B :: A :: context) C}
    (aPure : Syntax.Core.Pure a) (bPure : Syntax.Core.Pure b) (bodyPure : Syntax.Core.Pure body)
    (input : Env base context) :
    (bind2 a b body).eval base (bind2_pure aTotal bTotal cTotal aPure bPure bodyPure) input =
      body.eval base bodyPure (b.eval base bPure input, a.eval base aPure input, input) := by
  simp only [bind2, phrase_eval, Ty.share]

/-! ## Strict total orders over λCh keys -/

structure Order (ty : Ty) where
  lt : {context : Ctx} → Val context ty → Val context ty → Val context .bool
  rel : ty.denote base → ty.denote base → Bool
  pure : ∀ {context} {left right : Val context ty},
    Syntax.Core.Pure left → Syntax.Core.Pure right → Syntax.Core.Pure (lt left right)
  eval : ∀ {context} {left right : Val context ty}
    (lp : Syntax.Core.Pure left) (rp : Syntax.Core.Pure right) (input : Env base context),
    (lt left right).eval base (pure lp rp) input =
      rel (left.eval base lp input) (right.eval base rp input)
  irrefl : ∀ x, rel x x = false
  asymm : ∀ x y, rel x y = true → rel y x = false
  trans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true
  total : ∀ x y, rel x y = false → rel y x = false → x = y

def orderUnit : Order .unit where
  lt := fun _ _ => ch% false
  rel := fun _ _ => false
  pure := fun _ _ => rfl
  eval := fun _ _ _ => by simp only [phrase_eval, LiteralForm.denote]
  irrefl := fun _ => rfl
  asymm := fun _ _ h => nomatch h
  trans := fun _ _ _ h _ => nomatch h
  total := fun _ _ _ _ => rfl

def orderBool : Order .bool where
  lt := fun a b => ch% if a then false else b
  rel := fun a b => !a && b
  pure := fun lp rp => by
    simp only [Syntax.Core.Pure] at lp rp ⊢
    simp [Phrase.admitted, lp, rp]
  eval := fun {_ left _} lp rp input => by
    simp only [phrase_eval, LiteralForm.denote]
    cases left.eval base lp input <;> rfl
  irrefl := fun x => by cases x <;> rfl
  asymm := fun x y h => by cases x <;> cases y <;> simp_all
  trans := fun x y z h1 h2 => by cases x <;> cases y <;> cases z <;> simp_all
  total := fun x y h1 h2 => by cases x <;> cases y <;> simp_all

def orderNat : Order .nat where
  lt := fun a b => ch% a < b
  rel := Nat.blt
  pure := fun lp rp => by
    simp only [Syntax.Core.Pure] at lp rp ⊢
    simp [Phrase.admitted, lp, rp]
  eval := fun _ _ _ => by simp only [phrase_eval, BinaryOp.eval]
  irrefl := fun x => by
    cases h : x.blt x
    · rfl
    · exact absurd (Nat.blt_eq.mp h) (Nat.lt_irrefl x)
  asymm := fun x y h => by
    have hxy := Nat.blt_eq.mp h
    cases hyx : y.blt x
    · rfl
    · have := Nat.blt_eq.mp hyx; omega
  trans := fun x y z h1 h2 => Nat.blt_eq.mpr (Nat.lt_trans (Nat.blt_eq.mp h1) (Nat.blt_eq.mp h2))
  total := fun (x y : Nat) h1 h2 => by
    have h1' : ¬(x < y) := fun h => by rw [Nat.blt_eq.mpr h] at h1; cases h1
    have h2' : ¬(y < x) := fun h => by rw [Nat.blt_eq.mpr h] at h2; cases h2
    exact Nat.le_antisymm (Nat.le_of_not_lt h2') (Nat.le_of_not_lt h1')

def orderIndexNil : Order (.index []) where
  lt := fun _ _ => ch% false
  rel := fun _ _ => false
  pure := fun _ _ => rfl
  eval := fun _ _ _ => by simp only [phrase_eval, LiteralForm.denote]
  irrefl := fun _ => rfl
  asymm := fun _ _ h => nomatch h
  trans := fun _ _ _ h _ => nomatch h
  total := fun x y _ _ => by cases x; cases y; rfl

def orderIndexOne (n : Nat) : Order (.index [n]) where
  lt := fun a b => ch%
    match a - b with
    | inl _ => true
    | inr _ => false
  rel := fun a b => Nat.blt a.1.val b.1.val
  pure := fun lp rp => by
    simp only [Syntax.Core.Pure] at lp rp ⊢
    simp [Phrase.admitted, lp, rp]
  eval := fun {_ left right} lp rp input => by
    simp only [phrase_eval, LiteralForm.denote]
    generalize left.eval base lp input = x
    generalize right.eval base rp input = y
    by_cases hlt : x.1.val < y.1.val
    · rw [IndexArith.sub_below x y hlt]
      exact (Nat.blt_eq.mpr hlt).symm
    · have hle : y.1.val ≤ x.1.val := Nat.le_of_not_lt hlt
      rw [IndexArith.sub_inside x y hle]
      cases h : x.1.val.blt y.1.val
      · rfl
      · exact absurd (Nat.blt_eq.mp h) hlt
  irrefl := fun x => by
    cases h : x.1.val.blt x.1.val
    · rfl
    · exact absurd (Nat.blt_eq.mp h) (Nat.lt_irrefl _)
  asymm := fun x y h => by
    have hxy := Nat.blt_eq.mp h
    cases hyx : y.1.val.blt x.1.val
    · rfl
    · have := Nat.blt_eq.mp hyx; omega
  trans := fun x y z h1 h2 => Nat.blt_eq.mpr (Nat.lt_trans (Nat.blt_eq.mp h1) (Nat.blt_eq.mp h2))
  total := fun x y h1 h2 => by
    rcases x with ⟨⟨xv, hx⟩, ⟨⟩⟩
    rcases y with ⟨⟨yv, hy⟩, ⟨⟩⟩
    have h1' : ¬(xv < yv) := fun h => by rw [Nat.blt_eq.mpr h] at h1; cases h1
    have h2' : ¬(yv < xv) := fun h => by rw [Nat.blt_eq.mpr h] at h2; cases h2
    have eq : xv = yv := by omega
    subst eq
    rfl

def orderProduct {A B : Ty} (aTotal : A.total = true) (bTotal : B.total = true)
    (lo : Order A) (ro : Order B) : Order (.product A B) where
  lt := fun a b => ch% bind2 a b fun left right =>
    if lo.lt left.1 right.1 then true
    else if lo.lt right.1 left.1 then false
    else ro.lt left.2 right.2
  rel := fun x y => lo.rel x.1 y.1 || (!(lo.rel y.1 x.1) && ro.rel x.2 y.2)
  pure := fun {context left right} lp rp => by
    have pTotal : (Ty.product A B).total = true := total_product aTotal bTotal
    have f1 : Syntax.Core.Pure (.projectFirst (.var (.tail .head)) : Val (.product A B :: .product A B :: context) A) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have f0 : Syntax.Core.Pure (.projectFirst (.var .head) : Val (.product A B :: .product A B :: context) A) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have s1 : Syntax.Core.Pure (.projectSecond (.var (.tail .head)) : Val (.product A B :: .product A B :: context) B) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have s0 : Syntax.Core.Pure (.projectSecond (.var .head) : Val (.product A B :: .product A B :: context) B) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have c1 := lo.pure f1 f0
    have c2 := lo.pure f0 f1
    have c3 := ro.pure s1 s0
    apply bind2_pure pTotal pTotal rfl lp rp
    simp only [Syntax.Core.Pure] at c1 c2 c3 ⊢
    simp [Phrase.admitted, c1, c2, c3]
  eval := fun {context left right} lp rp input => by
    have pTotal : (Ty.product A B).total = true := total_product aTotal bTotal
    have f1 : Syntax.Core.Pure (.projectFirst (.var (.tail .head)) : Val (.product A B :: .product A B :: context) A) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have f0 : Syntax.Core.Pure (.projectFirst (.var .head) : Val (.product A B :: .product A B :: context) A) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have s1 : Syntax.Core.Pure (.projectSecond (.var (.tail .head)) : Val (.product A B :: .product A B :: context) B) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have s0 : Syntax.Core.Pure (.projectSecond (.var .head) : Val (.product A B :: .product A B :: context) B) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, aTotal, bTotal, pTotal]
    have bodyP : Syntax.Core.Pure
        (.ite (lo.lt (.projectFirst (.var (.tail .head))) (.projectFirst (.var .head)))
          (.bool true)
          (.ite (lo.lt (.projectFirst (.var .head)) (.projectFirst (.var (.tail .head))))
            (.bool false)
            (ro.lt (.projectSecond (.var (.tail .head))) (.projectSecond (.var .head)))) :
          Val (.product A B :: .product A B :: context) .bool) := by
      have c1 := lo.pure f1 f0
      have c2 := lo.pure f0 f1
      have c3 := ro.pure s1 s0
      simp only [Syntax.Core.Pure] at c1 c2 c3 ⊢
      simp [Phrase.admitted, c1, c2, c3]
    rw [bind2_eval pTotal pTotal rfl lp rp bodyP]
    simp only [phrase_eval, LiteralForm.denote]
    rw [lo.eval f1 f0, lo.eval f0 f1, ro.eval s1 s0]
    simp only [phrase_eval, Var.get]
    cases lo.rel (left.eval base lp input).1 (right.eval base rp input).1 <;>
      cases lo.rel (right.eval base rp input).1 (left.eval base lp input).1 <;> rfl
  irrefl := fun x => by simp [lo.irrefl, ro.irrefl]
  asymm := fun x y h => by
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · have hba := lo.asymm x.1 y.1 h1
      simp [hba, h1]
    · obtain ⟨hba, hr⟩ := Bool.and_eq_true_iff.mp h2
      have hba' : lo.rel y.1 x.1 = false := by simpa using hba
      have hr' := ro.asymm x.2 y.2 hr
      simp [hba', hr']
  trans := fun x y z h1 h2 => by
    rcases Bool.or_eq_true_iff.mp h1 with hxy | hxy
    · rcases Bool.or_eq_true_iff.mp h2 with hyz | hyz
      · simp [lo.trans x.1 y.1 z.1 hxy hyz]
      · obtain ⟨hzy, _⟩ := Bool.and_eq_true_iff.mp hyz
        cases hyz' : lo.rel y.1 z.1
        · have eq : y.1 = z.1 := lo.total y.1 z.1 hyz' (by simpa using hzy)
          rw [← eq]; simp [hxy]
        · simp [lo.trans x.1 y.1 z.1 hxy hyz']
    · obtain ⟨hyx, hr1⟩ := Bool.and_eq_true_iff.mp hxy
      cases hxy' : lo.rel x.1 y.1
      · have eq1 : x.1 = y.1 := lo.total x.1 y.1 hxy' (by simpa using hyx)
        rw [eq1]
        rcases Bool.or_eq_true_iff.mp h2 with hyz | hyz
        · simp [hyz]
        · obtain ⟨hzy, hr2⟩ := Bool.and_eq_true_iff.mp hyz
          simp [hzy, ro.trans x.2 y.2 z.2 hr1 hr2]
      · rcases Bool.or_eq_true_iff.mp h2 with hyz | hyz
        · simp [lo.trans x.1 y.1 z.1 hxy' hyz]
        · obtain ⟨hzy, _⟩ := Bool.and_eq_true_iff.mp hyz
          cases hyz' : lo.rel y.1 z.1
          · have eq : y.1 = z.1 := lo.total y.1 z.1 hyz' (by simpa using hzy)
            rw [← eq]; simp [hxy']
          · simp [lo.trans x.1 y.1 z.1 hxy' hyz']
  total := fun x y h1 h2 => by
    have hxy : lo.rel x.1 y.1 = false := by
      cases h : lo.rel x.1 y.1
      · rfl
      · simp [h] at h1
    have hyx : lo.rel y.1 x.1 = false := by
      cases h : lo.rel y.1 x.1
      · rfl
      · simp [h] at h2
    have eq1 : x.1 = y.1 := lo.total x.1 y.1 hxy hyx
    simp [hxy, hyx] at h1 h2
    exact Prod.ext eq1 (ro.total x.2 y.2 h1 h2)

def orderSum {A B : Ty} (aTotal : A.total = true) (bTotal : B.total = true)
    (lo : Order A) (ro : Order B) : Order (.sum A B) where
  lt := fun a b => ch% bind2 a b fun left right =>
    match left with
    | inl x =>
        match right with
        | inl y => lo.lt x y
        | inr _ => true
    | inr x =>
        match right with
        | inl _ => false
        | inr y => ro.lt x y
  rel := fun x y =>
    match x, y with
    | .inl u, .inl v => lo.rel u v
    | .inl _, .inr _ => true
    | .inr _, .inl _ => false
    | .inr u, .inr v => ro.rel u v
  pure := fun {context left right} lp rp => by
    have sTotal : (Ty.sum A B).total = true := Bool.and_eq_true_iff.mpr ⟨aTotal, bTotal⟩
    have cl := lo.pure (left := (.var (.tail .head) : Val (A :: A :: .sum A B :: .sum A B :: context) A))
      (right := (.var .head)) aTotal aTotal
    have cr := ro.pure (left := (.var (.tail .head) : Val (B :: B :: .sum A B :: .sum A B :: context) B))
      (right := (.var .head)) bTotal bTotal
    apply bind2_pure sTotal sTotal rfl lp rp
    simp only [Syntax.Core.Pure] at cl cr ⊢
    simp [Phrase.admitted, sTotal, cl, cr]
  eval := fun {context left right} lp rp input => by
    have sTotal : (Ty.sum A B).total = true := total_sum aTotal bTotal
    have bodyP : Syntax.Core.Pure
        (.valueSumCases (.var (.tail .head))
          (.valueSumCases (.var (.tail .head))
            (lo.lt (.var (.tail .head)) (.var .head))
            (.bool true))
          (.valueSumCases (.var (.tail .head))
            (.bool false)
            (ro.lt (.var (.tail .head)) (.var .head))) :
          Val (.sum A B :: .sum A B :: context) .bool) := by
      have cl := lo.pure (left := (.var (.tail .head) : Val (A :: A :: .sum A B :: .sum A B :: context) A))
        (right := (.var .head)) aTotal aTotal
      have cr := ro.pure (left := (.var (.tail .head) : Val (B :: B :: .sum A B :: .sum A B :: context) B))
        (right := (.var .head)) bTotal bTotal
      simp only [Syntax.Core.Pure] at cl cr ⊢
      simp [Phrase.admitted, sTotal, cl, cr]
    rw [bind2_eval sTotal sTotal rfl lp rp bodyP]
    simp only [phrase_eval, Var.get]
    cases left.eval base lp input with
    | inl u =>
        simp only [phrase_eval]
        cases right.eval base rp input with
        | inl v =>
            dsimp only
            rw [lo.eval (left := (.var (.tail .head) : Val (A :: A :: .sum A B :: .sum A B :: context) A))
              (right := (.var .head)) aTotal aTotal]
            simp only [phrase_eval, Var.get]
        | inr _ => simp only [phrase_eval, LiteralForm.denote]
    | inr u =>
        simp only [phrase_eval]
        cases right.eval base rp input with
        | inl _ => simp only [phrase_eval, LiteralForm.denote]
        | inr v =>
            dsimp only
            rw [ro.eval (left := (.var (.tail .head) : Val (B :: B :: .sum A B :: .sum A B :: context) B))
              (right := (.var .head)) bTotal bTotal]
            simp only [phrase_eval, Var.get]
  irrefl := fun x => by cases x with | inl u => exact lo.irrefl u | inr u => exact ro.irrefl u
  asymm := fun x y h => by
    cases x <;> cases y
    · exact lo.asymm _ _ h
    · rfl
    · cases h
    · exact ro.asymm _ _ h
  trans := fun x y z h1 h2 => by
    cases x <;> cases y <;> cases z
    · exact lo.trans _ _ _ h1 h2
    · rfl
    · cases h2
    · rfl
    · cases h1
    · cases h1
    · cases h2
    · exact ro.trans _ _ _ h1 h2
  total := fun x y h1 h2 => by
    cases x <;> cases y
    · exact congrArg Sum.inl (lo.total _ _ h1 h2)
    · cases h1
    · cases h2
    · exact congrArg Sum.inr (ro.total _ _ h1 h2)

def tensorFoldRel {shape : Shape} {elem : Ty} (eo : Order elem)
    (a b : Shape.Index shape → elem.denote base) :
    List (Shape.Index shape) → Unit ⊕ Bool
  | [] => .inl ()
  | idx :: rest =>
      if eo.rel (a idx) (b idx) then .inr true
      else if eo.rel (b idx) (a idx) then .inr false
      else tensorFoldRel eo a b rest

private theorem tensorFoldRel_eq_inl {shape : Shape} {elem : Ty} (eo : Order elem)
    (a b : Shape.Index shape → elem.denote base) :
    ∀ indices : List (Shape.Index shape),
      tensorFoldRel eo a b indices = .inl () ↔ ∀ idx ∈ indices, a idx = b idx
  | [] => Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | idx :: rest => by
      constructor
      · intro h i hi
        unfold tensorFoldRel at h
        split at h
        · cases h
        · split at h
          · cases h
          · rcases List.mem_cons.mp hi with rfl | hrest
            · exact eo.total _ _ (by simp_all) (by simp_all)
            · exact (tensorFoldRel_eq_inl eo a b rest).mp h i hrest
      · intro h
        have heq := h idx (List.Mem.head _)
        unfold tensorFoldRel
        simp [heq, eo.irrefl]
        exact (tensorFoldRel_eq_inl eo a b rest).mpr fun i hi => h i (List.Mem.tail _ hi)

private theorem tensorFoldRel_irrefl {shape : Shape} {elem : Ty} (eo : Order elem)
    (a : Shape.Index shape → elem.denote base) (indices : List (Shape.Index shape)) :
    tensorFoldRel eo a a indices = .inl () :=
  (tensorFoldRel_eq_inl eo a a indices).mpr fun _ _ => rfl

private theorem tensorFoldRel_asymm {shape : Shape} {elem : Ty} (eo : Order elem)
    (a b : Shape.Index shape → elem.denote base) :
    ∀ indices : List (Shape.Index shape),
      tensorFoldRel eo a b indices = .inr true → tensorFoldRel eo b a indices = .inr false
  | [], h => nomatch h
  | idx :: rest, h => by
      unfold tensorFoldRel at h ⊢
      split at h
      next hlt =>
        have hgt := eo.asymm _ _ hlt
        simp [hgt, hlt]
      next hnlt =>
        split at h
        · cases h
        · next hngt =>
          simp [hnlt, hngt]
          exact tensorFoldRel_asymm eo a b rest h

private theorem tensorFoldRel_trans {shape : Shape} {elem : Ty} (eo : Order elem)
    (a b c : Shape.Index shape → elem.denote base) :
    ∀ indices : List (Shape.Index shape),
      tensorFoldRel eo a b indices = .inr true →
      tensorFoldRel eo b c indices = .inr true →
      tensorFoldRel eo a c indices = .inr true
  | [], h1, _ => nomatch h1
  | idx :: rest, h1, h2 => by
      unfold tensorFoldRel at h1 h2 ⊢
      split at h1
      next hab =>
        split at h2
        next hbc => simp [eo.trans _ _ _ hab hbc]
        next hnbc =>
          split at h2
          · cases h2
          · next hncb =>
            have eq : b idx = c idx := eo.total _ _ (by simpa using hnbc) (by simpa using hncb)
            rw [← eq]; simp [hab]
      next hnab =>
        split at h1
        · cases h1
        · next hnba =>
          have eq : a idx = b idx := eo.total _ _ (by simpa using hnab) (by simpa using hnba)
          rw [eq]
          split at h2
          next hbc => simp [hbc]
          next hnbc =>
            split at h2
            · cases h2
            · next hncb =>
              simp [hnbc, hncb]
              exact tensorFoldRel_trans eo a b c rest h1 h2

private theorem tensorFoldRel_not_true {shape : Shape} {elem : Ty} (eo : Order elem)
    (a b : Shape.Index shape → elem.denote base) :
    ∀ indices : List (Shape.Index shape),
      (match tensorFoldRel eo a b indices with | .inl _ => false | .inr r => r) = false →
      (match tensorFoldRel eo b a indices with | .inl _ => false | .inr r => r) = false →
      ∀ idx ∈ indices, a idx = b idx
  | [], _, _, _, h => nomatch h
  | idx :: rest, h1, h2, i, hi => by
      unfold tensorFoldRel at h1 h2
      by_cases hab : eo.rel (a idx) (b idx) = true
      · simp [hab] at h1
      · by_cases hba : eo.rel (b idx) (a idx) = true
        · simp [hba] at h2
        · have habF : eo.rel (a idx) (b idx) = false := Bool.eq_false_iff.mpr hab
          have hbaF : eo.rel (b idx) (a idx) = false := Bool.eq_false_iff.mpr hba
          simp only [habF, hbaF, Bool.false_eq_true, ↓reduceIte] at h1 h2
          rcases List.mem_cons.mp hi with rfl | hrest
          · exact eo.total _ _ habF hbaF
          · exact tensorFoldRel_not_true eo a b rest h1 h2 i hrest

def orderTensor (shape : Shape) {elem : Ty} (eTotal : elem.total = true) (eo : Order elem) :
    Order (.tensor shape elem) where
  lt := fun a b => ch% bind2 a b fun left right =>
    match foldr (fun i rest =>
        if eo.lt left[i] right[i] then some true
        else if eo.lt right[i] left[i] then some false
        else rest) (none : Option 𝔹) (range shape) with
    | none => false
    | some earlier => earlier
  rel := fun a b =>
    match tensorFoldRel eo a b (Shape.enumerate shape) with
    | .inl _ => false
    | .inr r => r
  pure := fun {context left right} lp rp => by
    have tTotal : (Ty.tensor shape elem).total = true := eTotal
    have ia : Syntax.Core.Pure (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var (.tail .head)) :
        Val (.sum .unit .bool :: .index shape :: .tensor shape elem :: .tensor shape elem :: context) elem) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total, eTotal]
    have ib : Syntax.Core.Pure (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head)) :
        Val (.sum .unit .bool :: .index shape :: .tensor shape elem :: .tensor shape elem :: context) elem) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total, eTotal]
    have c1 := eo.pure ia ib
    have c2 := eo.pure ib ia
    have stepPure : Syntax.Core.Pure (.lam (.lam
        (.ite (eo.lt
            (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var (.tail .head)))
            (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head))))
          (.inr (.bool true))
          (.ite (eo.lt
              (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head)))
              (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var (.tail .head))))
            (.inr (.bool false))
            (.var .head)))) :
        Val (.tensor shape elem :: .tensor shape elem :: context)
          (.arrow (.index shape) (.arrow (.sum .unit .bool) (.sum .unit .bool)))) := by
      simp only [Syntax.Core.Pure] at c1 c2 ⊢
      simp [Phrase.admitted, Ty.total, c1, c2]
    have foldedPure : Syntax.Core.Pure (List.foldValue _ (.inl .unit) (.nullary (.positions shape)) :
        Val (.tensor shape elem :: .tensor shape elem :: context) (.sum .unit .bool)) :=
      List.foldValue_pure stepPure (by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total])
        (by simp [Syntax.Core.Pure, Phrase.admitted])
    apply bind2_pure tTotal tTotal rfl lp rp
    simp only [Syntax.Core.Pure] at foldedPure ⊢
    simp [Phrase.admitted, Ty.total, foldedPure]
  eval := fun {context left right} lp rp input => by
    have tTotal : (Ty.tensor shape elem).total = true := eTotal
    have ia : Syntax.Core.Pure (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var (.tail .head)) :
        Val (.sum .unit .bool :: .index shape :: .tensor shape elem :: .tensor shape elem :: context) elem) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total, eTotal]
    have ib : Syntax.Core.Pure (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head)) :
        Val (.sum .unit .bool :: .index shape :: .tensor shape elem :: .tensor shape elem :: context) elem) :=
      by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total, eTotal]
    have c1 := eo.pure ia ib
    have c2 := eo.pure ib ia
    let stepBody : Val (.sum .unit .bool :: .index shape :: .tensor shape elem :: .tensor shape elem :: context)
        (.sum .unit .bool) :=
      .ite (eo.lt
          (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var (.tail .head)))
          (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head))))
        (.inr (.bool true))
        (.ite (eo.lt
            (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head)))
            (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var (.tail .head))))
          (.inr (.bool false))
          (.var .head))
    let step : Val (.tensor shape elem :: .tensor shape elem :: context)
        (.arrow (.index shape) (.arrow (.sum .unit .bool) (.sum .unit .bool))) :=
      .lam (.lam stepBody)
    have stepBodyP : Syntax.Core.Pure stepBody := by
      simp only [Syntax.Core.Pure] at c1 c2 ⊢
      simp [stepBody, Phrase.admitted, Ty.total, c1, c2]
    have stepPure : Syntax.Core.Pure step := by
      simp only [Syntax.Core.Pure] at stepBodyP ⊢
      simp [step, Phrase.admitted, Ty.total, stepBodyP]
    have foldedPure : Syntax.Core.Pure (List.foldValue step (.inl .unit) (.nullary (.positions shape))) :=
      List.foldValue_pure stepPure (by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total])
        (by simp [Syntax.Core.Pure, Phrase.admitted])
    have bodyP : Syntax.Core.Pure (.valueSumCases (List.foldValue step (.inl .unit) (.nullary (.positions shape)))
        (.bool false) (.var .head)) := by
      simp only [Syntax.Core.Pure] at foldedPure ⊢
      simp [Phrase.admitted, Ty.total, foldedPure]
    rw [bind2_eval tTotal tTotal rfl lp rp bodyP]
    simp only [phrase_eval]
    rw [ListLaw.eval_foldValue (stepPure := stepPure)
      (initialPure := by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total])
      (valuesPure := by simp [Syntax.Core.Pure, Phrase.admitted])]
    have hlam : step.eval base stepPure
        (right.eval base rp input, left.eval base lp input, input) =
        (fun idx acc => stepBody.eval base stepBodyP
          (acc, idx, right.eval base rp input, left.eval base lp input, input)) := by
      funext idx acc
      dsimp only [step] at stepPure ⊢
      generalize stepBody = b at stepBodyP stepPure
      simp only [phrase_eval, Ty.share]
    have hinit : (Phrase.inl Phrase.unit : Val (.tensor shape elem :: .tensor shape elem :: context)
        (.sum .unit .bool)).eval base (by simp [Syntax.Core.Pure, Phrase.admitted, Ty.total])
        (right.eval base rp input, left.eval base lp input, input) = Sum.inl () := by
      simp only [phrase_eval]
    have hpos : ListLaw.denoteDecode base (.index shape)
        ((Phrase.nullary (.positions shape) : Val (.tensor shape elem :: .tensor shape elem :: context)
          (.list (.index shape))).eval base (by simp [Syntax.Core.Pure, Phrase.admitted])
          (right.eval base rp input, left.eval base lp input, input)) =
        Shape.enumerate shape := by
      simp only [phrase_eval, NullaryOp.eval]
      exact ListLaw.denoteDecode_encode base (.index shape) (Shape.enumerate shape)
    rw [hlam, hinit, hpos]
    have hfold : ∀ indices : List (Shape.Index shape),
        indices.foldr
          (fun idx acc =>
            if eo.rel (left.eval base lp input idx) (right.eval base rp input idx) = true then Sum.inr true
            else if eo.rel (right.eval base rp input idx) (left.eval base lp input idx) = true then Sum.inr false
            else acc)
          (Sum.inl ()) = tensorFoldRel eo (left.eval base lp input) (right.eval base rp input) indices := by
      intro indices
      induction indices with
      | nil => rfl
      | cons idx rest ih =>
          rw [List.foldr_cons, ih]
          rfl
    have stepEq :
        (fun (idx : (Ty.index shape).denote base) (acc : (Ty.sum .unit .bool).denote base) =>
          stepBody.eval base stepBodyP (acc, idx, right.eval base rp input, left.eval base lp input, input)) =
        (fun (idx : Shape.Index shape) (acc : Unit ⊕ Bool) =>
          if eo.rel (left.eval base lp input idx) (right.eval base rp input idx) = true then Sum.inr true
          else if eo.rel (right.eval base rp input idx) (left.eval base lp input idx) = true then Sum.inr false
          else acc) := by
      funext idx acc
      simp only [stepBody, phrase_eval, LiteralForm.denote]
      rw [eo.eval ia ib, eo.eval ib ia]
      simp only [phrase_eval, Var.get]
      cases eo.rel (left.eval base lp input idx) (right.eval base rp input idx) <;>
        cases eo.rel (right.eval base rp input idx) (left.eval base lp input idx) <;> rfl
    rw [stepEq, hfold]
    cases tensorFoldRel eo (left.eval base lp input) (right.eval base rp input) (Shape.enumerate shape) <;>
      simp only [phrase_eval, Var.get, LiteralForm.denote]
  irrefl := fun a => by rw [tensorFoldRel_irrefl]
  asymm := fun a b h => by
    cases hf : tensorFoldRel eo a b (Shape.enumerate shape) with
    | inl _ => rw [hf] at h; cases h
    | inr r =>
        rw [hf] at h
        cases r
        · cases h
        · rw [tensorFoldRel_asymm eo a b _ hf]
  trans := fun a b c h1 h2 => by
    cases hf1 : tensorFoldRel eo a b (Shape.enumerate shape) with
    | inl _ => rw [hf1] at h1; cases h1
    | inr r1 =>
        rw [hf1] at h1
        cases r1
        · cases h1
        · cases hf2 : tensorFoldRel eo b c (Shape.enumerate shape) with
          | inl _ => rw [hf2] at h2; cases h2
          | inr r2 =>
              rw [hf2] at h2
              cases r2
              · cases h2
              · rw [tensorFoldRel_trans eo a b c _ hf1 hf2]
  total := fun a b h1 h2 => by
    funext idx
    exact tensorFoldRel_not_true eo a b (Shape.enumerate shape) h1 h2 idx (Shape.mem_enumerate shape idx)

def keyOrder? : {ty : Ty} → Syntax.Core.Key ty → Option (Order ty)
  | _, .unit => some orderUnit
  | _, .bool => some orderBool
  | _, .nat => some orderNat
  | _, .index [] => some orderIndexNil
  | _, .index [n] => some (orderIndexOne n)
  | _, .index (_ :: _ :: _) => none
  | _, .product lk rk =>
      (keyOrder? lk).bind fun lo =>
        (keyOrder? rk).map fun ro =>
          orderProduct (Syntax.Core.Key.total lk) (Syntax.Core.Key.total rk) lo ro
  | _, .sum lk rk =>
      (keyOrder? lk).bind fun lo =>
        (keyOrder? rk).map fun ro =>
          orderSum (Syntax.Core.Key.total lk) (Syntax.Core.Key.total rk) lo ro
  | _, .tensor shape ek =>
      (keyOrder? ek).map fun eo => orderTensor shape (Syntax.Core.Key.total ek) eo
  | _, .data _ _ => none

/-! ## Pure alternating bottom-up merge-sort-and-coalesce semantics -/

section Semantics

variable {α : Type} (rel : α → α → Bool)

def dirRel (asc : Bool) (a b : α) : Bool :=
  if asc then rel a b else rel b a

noncomputable def mergeStep (asc : Bool) :
    List (α × NNReal) × List (α × NNReal) × List (α × NNReal) →
      List (α × NNReal) × List (α × NNReal) × List (α × NNReal)
  | ([], [], acc) => ([], [], acc)
  | ([], y :: yt, acc) => ([], yt, y :: acc)
  | (x :: xt, [], acc) => (xt, [], x :: acc)
  | (x :: xt, y :: yt, acc) =>
      if dirRel rel asc x.1 y.1 then (xt, y :: yt, x :: acc)
      else if dirRel rel asc y.1 x.1 then (x :: xt, yt, y :: acc)
      else (xt, yt, (x.1, NNReal.add x.2 y.2) :: acc)

def runSteps {β : Type} (step : β → β) : Nat → β → β
  | 0, st => st
  | n + 1, st => step (runSteps step n st)

theorem foldr_const_eq_runSteps {γ β : Type} (step : β → β) (init : β) :
    ∀ l : List γ, l.foldr (fun _ st => step st) init = runSteps step l.length init
  | [] => rfl
  | _ :: rest => congrArg step (foldr_const_eq_runSteps step init rest)

noncomputable def merge (asc : Bool) (xs ys : List (α × NNReal)) : List (α × NNReal) :=
  (runSteps (mergeStep rel asc) (xs.length + ys.length) (xs, ys, [])).2.2

def revStep : List (α × NNReal) × List (α × NNReal) → List (α × NNReal) × List (α × NNReal)
  | ([], acc) => ([], acc)
  | (x :: xt, acc) => (xt, x :: acc)

def revRows (xs : List (α × NNReal)) : List (α × NNReal) :=
  (runSteps revStep xs.length (xs, [])).2

noncomputable def initRunsStep (row : α × NNReal) :
    (Unit ⊕ (α × NNReal)) × List (List (α × NNReal)) →
      (Unit ⊕ (α × NNReal)) × List (List (α × NNReal))
  | (.inl (), runs) => (.inr row, runs)
  | (.inr p, runs) =>
      if rel row.1 p.1 then (.inl (), [row, p] :: runs)
      else if rel p.1 row.1 then (.inl (), [p, row] :: runs)
      else (.inl (), [(row.1, NNReal.add row.2 p.2)] :: runs)

noncomputable def initRuns (rows : List (α × NNReal)) : List (List (α × NNReal)) :=
  match rows.foldr (initRunsStep rel) (.inl (), []) with
  | (.inl (), runs) => runs
  | (.inr p, runs) => [p] :: runs

noncomputable def mergePairsStep (asc : Bool) (run : List (α × NNReal)) :
    (Unit ⊕ List (α × NNReal)) × List (List (α × NNReal)) →
      (Unit ⊕ List (α × NNReal)) × List (List (α × NNReal))
  | (.inl (), out) => (.inr run, out)
  | (.inr p, out) => (.inl (), merge rel asc run p :: out)

noncomputable def mergePairs (asc : Bool) (runs : List (List (α × NNReal))) :
    List (List (α × NNReal)) :=
  match runs.foldr (mergePairsStep rel asc) (.inl (), []) with
  | (.inl (), out) => out
  | (.inr p, out) => revRows p :: out

noncomputable def passStep : Bool × List (List (α × NNReal)) → Bool × List (List (α × NNReal))
  | (asc, []) => (asc, [])
  | (asc, [r]) => (asc, [r])
  | (asc, r1 :: r2 :: rest) => (!asc, mergePairs rel asc (r1 :: r2 :: rest))

noncomputable def sortCompact (rows : List (α × NNReal)) : List (α × NNReal) :=
  match (runSteps (passStep rel) (initRuns rel rows).length (true, initRuns rel rows)).2 with
  | [] => []
  | r :: _ => r

/-! ### Measure preservation -/

private theorem rtMeasure_nil (space : Space α) :
    RuntimeTable.measure space [] = Measure.zero space := rfl

private theorem rtMeasure_cons (space : Space α) (row : α × NNReal) (rest : List (α × NNReal)) :
    RuntimeTable.measure space (row :: rest) =
      Measure.add (Measure.smul (ENNReal.finite row.2) (Measure.dirac space row.1))
        (RuntimeTable.measure space rest) := rfl

private noncomputable def runsMeasure (space : Space α) : List (List (α × NNReal)) → Measure space
  | [] => Measure.zero space
  | r :: rest => Measure.add (RuntimeTable.measure space r) (runsMeasure space rest)

private theorem measure_add_left_comm {space : Space α} (a b c : Measure space) :
    Measure.add a (Measure.add b c) = Measure.add b (Measure.add a c) := by
  rw [← Measure.add_assoc, Measure.add_comm a b, Measure.add_assoc]

private theorem measure_mergeStep (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (asc : Bool) (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)) :
    Measure.add (RuntimeTable.measure space (mergeStep rel asc st).1)
      (Measure.add (RuntimeTable.measure space (mergeStep rel asc st).2.1)
        (RuntimeTable.measure space (mergeStep rel asc st).2.2)) =
    Measure.add (RuntimeTable.measure space st.1)
      (Measure.add (RuntimeTable.measure space st.2.1)
        (RuntimeTable.measure space st.2.2)) := by
  rcases st with ⟨xs, ys, acc⟩
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y yt =>
          simp only [mergeStep, rtMeasure_nil, rtMeasure_cons, Measure.zero_add]
          rw [measure_add_left_comm, Measure.add_assoc]
  | cons x xt =>
      cases ys with
      | nil =>
          simp only [mergeStep, rtMeasure_nil, rtMeasure_cons, Measure.zero_add]
          rw [measure_add_left_comm, Measure.add_assoc]
      | cons y yt =>
          simp only [mergeStep]
          cases h1 : dirRel rel asc x.1 y.1 with
          | true =>
              simp only [↓reduceIte, rtMeasure_cons]
              generalize Measure.add (Measure.smul (ENNReal.finite y.2) (Measure.dirac space y.1))
                (RuntimeTable.measure space yt) = my_all
              rw [measure_add_left_comm my_all, measure_add_left_comm (RuntimeTable.measure space xt),
                Measure.add_assoc]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : dirRel rel asc y.1 x.1 with
              | true =>
                  simp only [↓reduceIte, rtMeasure_cons]
                  congr 1
                  rw [measure_add_left_comm, Measure.add_assoc]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, rtMeasure_cons]
                  have heq : x.1 = y.1 := by
                    cases asc
                    · exact (htotal y.1 x.1 h1 h2).symm
                    · exact htotal x.1 y.1 h1 h2
                  rw [heq,
                    show ENNReal.finite (NNReal.add x.2 y.2) =
                      ENNReal.add (ENNReal.finite x.2) (ENNReal.finite y.2) from rfl,
                    ← Merged.smul_add_scales]
                  generalize Measure.smul (ENNReal.finite x.2) (Measure.dirac space y.1) = mx
                  generalize Measure.smul (ENNReal.finite y.2) (Measure.dirac space y.1) = my
                  generalize RuntimeTable.measure space xt = mxt
                  generalize RuntimeTable.measure space yt = myt
                  generalize RuntimeTable.measure space acc = macc
                  calc
                    Measure.add mxt (Measure.add myt (Measure.add (Measure.add mx my) macc))
                        = Measure.add mxt (Measure.add (Measure.add mx my) (Measure.add myt macc)) := by
                          rw [← Measure.add_assoc myt, Measure.add_comm myt (Measure.add mx my), Measure.add_assoc]
                    _ = Measure.add mxt (Measure.add mx (Measure.add my (Measure.add myt macc))) := by
                          rw [Measure.add_assoc mx my]
                    _ = Measure.add (Measure.add mx mxt) (Measure.add (Measure.add my myt) macc) := by
                          rw [← Measure.add_assoc mxt mx, Measure.add_comm mxt mx, Measure.add_assoc my myt macc]

private theorem mergeStep_len (asc : Bool)
    (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)) :
    (mergeStep rel asc st).1.length + (mergeStep rel asc st).2.1.length ≤
      st.1.length + st.2.1.length - 1 := by
  rcases st with ⟨xs, ys, acc⟩
  cases xs with
  | nil => cases ys <;> simp [mergeStep]
  | cons x xt =>
      cases ys with
      | nil => simp [mergeStep]
      | cons y yt =>
          simp only [mergeStep]
          cases h1 : dirRel rel asc x.1 y.1 with
          | true => simp; omega
          | false =>
              cases h2 : dirRel rel asc y.1 x.1 <;> (simp; try omega)

private theorem runSteps_mergeStep_drain (asc : Bool) :
    ∀ (n : Nat) (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)),
      st.1.length + st.2.1.length ≤ n →
      (runSteps (mergeStep rel asc) n st).1 = [] ∧ (runSteps (mergeStep rel asc) n st).2.1 = []
  | 0, ⟨xs, ys, acc⟩, h => by
      cases xs <;> cases ys <;> simp [runSteps] at h ⊢
  | n + 1, st, h => by
      have step : (mergeStep rel asc st).1.length + (mergeStep rel asc st).2.1.length ≤ n := by
        have := mergeStep_len rel asc st; omega
      have hcomm : ∀ (m : Nat) (s : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)),
          runSteps (mergeStep rel asc) (m + 1) s =
            runSteps (mergeStep rel asc) m (mergeStep rel asc s) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ k ih => intro s; exact congrArg (mergeStep rel asc) (ih s)
      rw [hcomm]
      exact runSteps_mergeStep_drain asc n (mergeStep rel asc st) step

private theorem measure_runSteps_mergeStep (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y) (asc : Bool) :
    ∀ (n : Nat) (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)),
      Measure.add (RuntimeTable.measure space (runSteps (mergeStep rel asc) n st).1)
        (Measure.add (RuntimeTable.measure space (runSteps (mergeStep rel asc) n st).2.1)
          (RuntimeTable.measure space (runSteps (mergeStep rel asc) n st).2.2)) =
      Measure.add (RuntimeTable.measure space st.1)
        (Measure.add (RuntimeTable.measure space st.2.1)
          (RuntimeTable.measure space st.2.2))
  | 0, _ => rfl
  | n + 1, st =>
      (measure_mergeStep rel space htotal asc (runSteps (mergeStep rel asc) n st)).trans
        (measure_runSteps_mergeStep space htotal asc n st)

private theorem measure_merge (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (asc : Bool) (xs ys : List (α × NNReal)) :
    RuntimeTable.measure space (merge rel asc xs ys) =
      Measure.add (RuntimeTable.measure space xs) (RuntimeTable.measure space ys) := by
  have inv := measure_runSteps_mergeStep rel space htotal asc (xs.length + ys.length) (xs, ys, [])
  obtain ⟨h1, h2⟩ := runSteps_mergeStep_drain rel asc (xs.length + ys.length) (xs, ys, []) (Nat.le_refl _)
  rw [h1, h2] at inv
  simp only [rtMeasure_nil, Measure.zero_add, Measure.add_zero] at inv
  exact inv

private theorem runSteps_revStep_eq :
    ∀ (n : Nat) (xs acc : List (α × NNReal)),
      xs.length ≤ n → runSteps revStep n (xs, acc) = ([], xs.reverseAux acc)
  | 0, [], acc, _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | n + 1, [], acc, _ => by
      have hcomm : ∀ (m : Nat) (s : List (α × NNReal) × List (α × NNReal)),
          runSteps revStep (m + 1) s = runSteps revStep m (revStep s) := by
        intro m; induction m with | zero => intro _; rfl | succ k ih => intro s; exact congrArg revStep (ih s)
      rw [hcomm]
      exact runSteps_revStep_eq n [] acc (Nat.zero_le _)
  | n + 1, x :: xt, acc, h => by
      have hcomm : ∀ (m : Nat) (s : List (α × NNReal) × List (α × NNReal)),
          runSteps revStep (m + 1) s = runSteps revStep m (revStep s) := by
        intro m; induction m with | zero => intro _; rfl | succ k ih => intro s; exact congrArg revStep (ih s)
      rw [hcomm]
      exact runSteps_revStep_eq n xt (x :: acc) (by simp at h; omega)

private theorem revRows_eq_reverse (xs : List (α × NNReal)) :
    revRows xs = xs.reverse := by
  unfold revRows
  rw [runSteps_revStep_eq xs.length xs [] (Nat.le_refl _)]
  rfl

private theorem measure_reverseAux (space : Space α) :
    ∀ (xs acc : List (α × NNReal)),
      RuntimeTable.measure space (xs.reverseAux acc) =
        Measure.add (RuntimeTable.measure space xs) (RuntimeTable.measure space acc)
  | [], acc => (Measure.zero_add _).symm
  | x :: xt, acc => by
      simp only [List.reverseAux, rtMeasure_cons]
      rw [measure_reverseAux space xt (x :: acc), rtMeasure_cons]
      rw [← Measure.add_assoc, Measure.add_comm (RuntimeTable.measure space xt), Measure.add_assoc]

private theorem measure_revRows (space : Space α) (xs : List (α × NNReal)) :
    RuntimeTable.measure space (revRows xs) = RuntimeTable.measure space xs := by
  rw [revRows_eq_reverse, List.reverse, measure_reverseAux, rtMeasure_nil, Measure.add_zero]

private theorem measure_initRuns (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (rows : List (α × NNReal)) :
    runsMeasure space (initRuns rel rows) = RuntimeTable.measure space rows := by
  suffices h :
      let f := rows.foldr (initRunsStep rel) (.inl (), [])
      Measure.add (match f.1 with
        | .inl () => Measure.zero space
        | .inr p => Measure.smul (ENNReal.finite p.2) (Measure.dirac space p.1))
        (runsMeasure space f.2) = RuntimeTable.measure space rows by
    unfold initRuns
    generalize rows.foldr (initRunsStep rel) (.inl (), []) = f at h ⊢
    rcases f with ⟨pend, runs⟩
    cases pend with
    | inl u =>
        cases u
        simpa only [Measure.zero_add] using h
    | inr p =>
        simpa only [runsMeasure, rtMeasure_cons, rtMeasure_nil, Measure.add_zero] using h
  induction rows with
  | nil => simp [runsMeasure, rtMeasure_nil]
  | cons row rest ih =>
      simp only [List.foldr_cons]
      generalize rest.foldr (initRunsStep rel) (.inl (), []) = f at ih ⊢
      rcases f with ⟨pend, runs⟩
      cases pend with
      | inl u =>
          cases u
          dsimp only at ih ⊢
          rw [Measure.zero_add] at ih
          simp only [initRunsStep, rtMeasure_cons, ih]
      | inr p =>
          dsimp only at ih ⊢
          simp only [initRunsStep]
          cases h1 : rel row.1 p.1 with
          | true =>
              simp only [↓reduceIte, runsMeasure, rtMeasure_cons, rtMeasure_nil, Measure.zero_add, Measure.add_zero]
              rw [Measure.add_assoc, ih]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : rel p.1 row.1 with
              | true =>
                  simp only [↓reduceIte, runsMeasure, rtMeasure_cons, rtMeasure_nil, Measure.zero_add, Measure.add_zero]
                  rw [Measure.add_comm (Measure.smul (ENNReal.finite p.2) _), Measure.add_assoc, ih]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, runsMeasure, rtMeasure_cons, rtMeasure_nil,
                    Measure.zero_add, Measure.add_zero]
                  have heq := htotal row.1 p.1 h1 h2
                  rw [heq,
                    show ENNReal.finite (NNReal.add row.2 p.2) =
                      ENNReal.add (ENNReal.finite row.2) (ENNReal.finite p.2) from rfl,
                    ← Merged.smul_add_scales, Measure.add_assoc, ih]

private theorem measure_mergePairs (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (asc : Bool) (runs : List (List (α × NNReal))) :
    runsMeasure space (mergePairs rel asc runs) = runsMeasure space runs := by
  suffices h :
      let f := runs.foldr (mergePairsStep rel asc) (.inl (), [])
      Measure.add (match f.1 with
        | .inl () => Measure.zero space
        | .inr p => RuntimeTable.measure space p)
        (runsMeasure space f.2) = runsMeasure space runs by
    unfold mergePairs
    generalize runs.foldr (mergePairsStep rel asc) (.inl (), []) = f at h ⊢
    rcases f with ⟨pend, out⟩
    cases pend with
    | inl u =>
        cases u
        simpa only [Measure.zero_add] using h
    | inr p =>
        simpa only [runsMeasure, measure_revRows] using h
  induction runs with
  | nil => simp [runsMeasure]
  | cons r rest ih =>
      simp only [List.foldr_cons]
      generalize rest.foldr (mergePairsStep rel asc) (.inl (), []) = f at ih ⊢
      rcases f with ⟨pend, out⟩
      cases pend with
      | inl u =>
          cases u
          dsimp only at ih ⊢
          rw [Measure.zero_add] at ih
          simp only [mergePairsStep, runsMeasure, ih]
      | inr p =>
          dsimp only at ih ⊢
          simp only [mergePairsStep, runsMeasure, Measure.zero_add]
          rw [measure_merge rel space htotal asc r p, Measure.add_assoc, ih]

private theorem measure_passStep (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (st : Bool × List (List (α × NNReal))) :
    runsMeasure space (passStep rel st).2 = runsMeasure space st.2 := by
  rcases st with ⟨asc, runs⟩
  cases runs with
  | nil => rfl
  | cons r rest =>
      cases rest with
      | nil => rfl
      | cons r2 rest2 => exact measure_mergePairs rel space htotal asc (r :: r2 :: rest2)

private theorem measure_runSteps_passStep (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y) :
    ∀ (n : Nat) (st : Bool × List (List (α × NNReal))),
      runsMeasure space (runSteps (passStep rel) n st).2 = runsMeasure space st.2
  | 0, _ => rfl
  | n + 1, st =>
      (measure_passStep rel space htotal (runSteps (passStep rel) n st)).trans
        (measure_runSteps_passStep space htotal n st)

private theorem mergePairs_length (asc : Bool) (runs : List (List (α × NNReal))) :
    (mergePairs rel asc runs).length = (runs.length + 1) / 2 := by
  suffices h :
      let f := runs.foldr (mergePairsStep rel asc) (.inl (), [])
      2 * f.2.length + (match f.1 with | .inl () => 0 | .inr _ => 1) = runs.length by
    unfold mergePairs
    generalize runs.foldr (mergePairsStep rel asc) (.inl (), []) = f at h ⊢
    rcases f with ⟨pend, out⟩
    cases pend with
    | inl u => cases u; dsimp only at h ⊢; omega
    | inr p => dsimp only [List.length_cons] at h ⊢; omega
  induction runs with
  | nil => simp
  | cons r rest ih =>
      simp only [List.foldr_cons]
      generalize rest.foldr (mergePairsStep rel asc) (.inl (), []) = f at ih ⊢
      rcases f with ⟨pend, out⟩
      cases pend with
      | inl u => cases u; simp [mergePairsStep] at ih ⊢; omega
      | inr p => simp [mergePairsStep] at ih ⊢; omega

private theorem passStep_length_shrink (st : Bool × List (List (α × NNReal))) :
    (passStep rel st).2.length ≤ max 1 (st.2.length - 1) := by
  rcases st with ⟨asc, runs⟩
  cases runs with
  | nil => simp [passStep]
  | cons r rest =>
      cases rest with
      | nil => simp [passStep]
      | cons r2 rest2 =>
          simp only [passStep, mergePairs_length, List.length_cons]
          omega

private theorem runSteps_passStep_length :
    ∀ (n : Nat) (st : Bool × List (List (α × NNReal))),
      st.2.length ≤ n + 1 → (runSteps (passStep rel) n st).2.length ≤ 1
  | 0, st, h => h
  | n + 1, st, h => by
      have hcomm : ∀ (m : Nat) (s : Bool × List (List (α × NNReal))),
          runSteps (passStep rel) (m + 1) s = runSteps (passStep rel) m (passStep rel s) := by
        intro m; induction m with | zero => intro _; rfl | succ k ih => intro s; exact congrArg (passStep rel) (ih s)
      rw [hcomm]
      have hsh := passStep_length_shrink rel st
      exact runSteps_passStep_length n (passStep rel st) (by omega)

@[trust_claim] theorem measure_sortCompact (space : Space α)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (rows : List (α × NNReal)) :
    RuntimeTable.measure space (sortCompact rel rows) = RuntimeTable.measure space rows := by
  unfold sortCompact
  have hlen := runSteps_passStep_length rel (initRuns rel rows).length (true, initRuns rel rows) (Nat.le_succ _)
  have hmeas := measure_runSteps_passStep rel space htotal (initRuns rel rows).length (true, initRuns rel rows)
  cases hf : (runSteps (passStep rel) (initRuns rel rows).length (true, initRuns rel rows)).2 with
  | nil =>
      rw [hf] at hmeas
      rw [← measure_initRuns rel space htotal rows]
      exact hmeas
  | cons r rest =>
      rw [hf] at hlen hmeas
      cases rest with
      | nil =>
          simp only [runsMeasure, Measure.add_zero] at hmeas
          exact hmeas.trans (measure_initRuns rel space htotal rows)
      | cons _ _ => simp at hlen

/-! ### Ordering, duplicate elimination, and cardinality bound -/

def StrictOrdered (r : α → α → Bool) (l : List (α × NNReal)) : Prop :=
  List.Pairwise (fun a b => r a.1 b.1 = true) l

private theorem dirRel_asymm (hasymm : ∀ x y, rel x y = true → rel y x = false)
    (asc : Bool) (x y : α) (h : dirRel rel asc x y = true) : dirRel rel asc y x = false := by
  cases asc <;> exact hasymm _ _ h

private theorem dirRel_trans (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (asc : Bool) (x y z : α) (h1 : dirRel rel asc x y = true) (h2 : dirRel rel asc y z = true) :
    dirRel rel asc x z = true := by
  cases asc
  · exact htrans z y x h2 h1
  · exact htrans x y z h1 h2

private theorem dirRel_flip (asc : Bool) (x y : α) :
    dirRel rel (!asc) x y = dirRel rel asc y x := by
  cases asc <;> rfl

private theorem strictOrdered_reverseAux
    (xs acc : List (α × NNReal)) (asc : Bool)
    (hxs : StrictOrdered (dirRel rel asc) xs)
    (hacc : StrictOrdered (dirRel rel (!asc)) acc)
    (hcross : ∀ a ∈ acc, ∀ x ∈ xs, dirRel rel asc a.1 x.1 = true) :
    StrictOrdered (dirRel rel (!asc)) (xs.reverseAux acc) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xt ih =>
      simp only [List.reverseAux]
      obtain ⟨hx_xt, hxt⟩ := List.pairwise_cons.mp hxs
      apply ih (x :: acc) hxt
      · exact List.pairwise_cons.mpr ⟨fun a ha => by
          rw [dirRel_flip]
          exact hcross a ha x (List.Mem.head _), hacc⟩
      · intro a ha y hy
        rcases List.mem_cons.mp ha with rfl | ha_acc
        · exact hx_xt y hy
        · exact hcross a ha_acc y (List.Mem.tail _ hy)

private theorem strictOrdered_revRows (asc : Bool) (xs : List (α × NNReal))
    (hxs : StrictOrdered (dirRel rel asc) xs) :
    StrictOrdered (dirRel rel (!asc)) (revRows xs) := by
  rw [revRows_eq_reverse, List.reverse]
  exact strictOrdered_reverseAux rel xs [] asc hxs List.Pairwise.nil (fun _ h => nomatch h)

private def MergeInv (asc : Bool)
    (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)) : Prop :=
  StrictOrdered (dirRel rel asc) st.1 ∧
  StrictOrdered (dirRel rel asc) st.2.1 ∧
  StrictOrdered (dirRel rel (!asc)) st.2.2 ∧
  (∀ a ∈ st.2.2, ∀ x ∈ st.1, dirRel rel asc a.1 x.1 = true) ∧
  (∀ a ∈ st.2.2, ∀ y ∈ st.2.1, dirRel rel asc a.1 y.1 = true)

private theorem mergeStep_inv
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (asc : Bool) (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal))
    (h : MergeInv rel asc st) : MergeInv rel asc (mergeStep rel asc st) := by
  rcases st with ⟨xs, ys, acc⟩
  obtain ⟨hxs, hys, hacc, hax, hay⟩ := h
  cases xs with
  | nil =>
      cases ys with
      | nil => exact ⟨hxs, hys, hacc, hax, hay⟩
      | cons y yt =>
          obtain ⟨hy_yt, hyt⟩ := List.pairwise_cons.mp hys
          refine ⟨List.Pairwise.nil, hyt,
            List.pairwise_cons.mpr ⟨(fun a ha => by rw [dirRel_flip]; exact hay a ha y (List.Mem.head _)), hacc⟩,
            (fun _ _ _ h => nomatch h), fun a ha z hz => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha_acc
          · exact hy_yt z hz
          · exact hay a ha_acc z (List.Mem.tail _ hz)
  | cons x xt =>
      cases ys with
      | nil =>
          obtain ⟨hx_xt, hxt⟩ := List.pairwise_cons.mp hxs
          refine ⟨hxt, List.Pairwise.nil,
            List.pairwise_cons.mpr ⟨(fun a ha => by rw [dirRel_flip]; exact hax a ha x (List.Mem.head _)), hacc⟩,
            (fun a ha z hz => ?_), (fun _ _ _ h => nomatch h)⟩
          rcases List.mem_cons.mp ha with rfl | ha_acc
          · exact hx_xt z hz
          · exact hax a ha_acc z (List.Mem.tail _ hz)
      | cons y yt =>
          obtain ⟨hx_xt, hxt⟩ := List.pairwise_cons.mp hxs
          obtain ⟨hy_yt, hyt⟩ := List.pairwise_cons.mp hys
          simp only [mergeStep]
          cases h1 : dirRel rel asc x.1 y.1 with
          | true =>
              simp only [↓reduceIte]
              refine ⟨hxt, List.pairwise_cons.mpr ⟨hy_yt, hyt⟩,
                List.pairwise_cons.mpr ⟨(fun a ha => by rw [dirRel_flip]; exact hax a ha x (List.Mem.head _)), hacc⟩,
                (fun a ha z hz => ?_), (fun a ha z hz => ?_)⟩
              · rcases List.mem_cons.mp ha with rfl | ha_acc
                · exact hx_xt z hz
                · exact hax a ha_acc z (List.Mem.tail _ hz)
              · rcases List.mem_cons.mp ha with rfl | ha_acc
                · rcases List.mem_cons.mp hz with rfl | hz_yt
                  · exact h1
                  · exact dirRel_trans rel htrans asc _ y.1 z.1 h1 (hy_yt z hz_yt)
                · exact hay a ha_acc z hz
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : dirRel rel asc y.1 x.1 with
              | true =>
                  simp only [↓reduceIte]
                  refine ⟨List.pairwise_cons.mpr ⟨hx_xt, hxt⟩, hyt,
                    List.pairwise_cons.mpr ⟨(fun a ha => by rw [dirRel_flip]; exact hay a ha y (List.Mem.head _)), hacc⟩,
                    (fun a ha z hz => ?_), (fun a ha z hz => ?_)⟩
                  · rcases List.mem_cons.mp ha with rfl | ha_acc
                    · rcases List.mem_cons.mp hz with rfl | hz_xt
                      · exact h2
                      · exact dirRel_trans rel htrans asc _ x.1 z.1 h2 (hx_xt z hz_xt)
                    · exact hax a ha_acc z hz
                  · rcases List.mem_cons.mp ha with rfl | ha_acc
                    · exact hy_yt z hz
                    · exact hay a ha_acc z (List.Mem.tail _ hz)
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have heq : x.1 = y.1 := by
                    cases asc
                    · exact (htotal y.1 x.1 h1 h2).symm
                    · exact htotal x.1 y.1 h1 h2
                  refine ⟨hxt, hyt,
                    List.pairwise_cons.mpr ⟨(fun a ha => by rw [dirRel_flip]; exact hax a ha x (List.Mem.head _)), hacc⟩,
                    (fun a ha z hz => ?_), (fun a ha z hz => ?_)⟩
                  · rcases List.mem_cons.mp ha with rfl | ha_acc
                    · exact hx_xt z hz
                    · exact hax a ha_acc z (List.Mem.tail _ hz)
                  · rcases List.mem_cons.mp ha with rfl | ha_acc
                    · change dirRel rel asc x.1 z.1 = true
                      rw [heq]; exact hy_yt z hz
                    · exact hay a ha_acc z (List.Mem.tail _ hz)

private theorem runSteps_mergeStep_inv
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (asc : Bool) :
    ∀ (n : Nat) (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)),
      MergeInv rel asc st → MergeInv rel asc (runSteps (mergeStep rel asc) n st)
  | 0, _, h => h
  | n + 1, st, h => mergeStep_inv rel htrans htotal asc _ (runSteps_mergeStep_inv htrans htotal asc n st h)

private theorem strictOrdered_merge
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (asc : Bool) (xs ys : List (α × NNReal))
    (hxs : StrictOrdered (dirRel rel asc) xs) (hys : StrictOrdered (dirRel rel asc) ys) :
    StrictOrdered (dirRel rel (!asc)) (merge rel asc xs ys) :=
  (runSteps_mergeStep_inv rel htrans htotal asc (xs.length + ys.length) (xs, ys, [])
    ⟨hxs, hys, List.Pairwise.nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩).2.2.1

private theorem strictOrdered_initRuns (rows : List (α × NNReal)) :
    ∀ r ∈ initRuns rel rows, StrictOrdered (dirRel rel true) r := by
  suffices h :
      ∀ r ∈ (rows.foldr (initRunsStep rel) (.inl (), [])).2, StrictOrdered (dirRel rel true) r by
    unfold initRuns
    generalize rows.foldr (initRunsStep rel) (.inl (), []) = f at h ⊢
    rcases f with ⟨pend, runs⟩
    cases pend with
    | inl u => cases u; exact h
    | inr p =>
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact List.pairwise_singleton _ _
        · exact h r hrest
  induction rows with
  | nil => intro _ h; cases h
  | cons row rest ih =>
      simp only [List.foldr_cons]
      generalize rest.foldr (initRunsStep rel) (.inl (), []) = f at ih ⊢
      rcases f with ⟨pend, runs⟩
      cases pend with
      | inl u => cases u; exact ih
      | inr p =>
          simp only [initRunsStep]
          cases h1 : rel row.1 p.1 with
          | true =>
              simp only [↓reduceIte]
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hrest
              · exact List.pairwise_cons.mpr ⟨(fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact h1
                  · cases hz'), List.pairwise_singleton _ _⟩
              · exact ih r hrest
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : rel p.1 row.1 with
              | true =>
                  simp only [↓reduceIte]
                  intro r hr
                  rcases List.mem_cons.mp hr with rfl | hrest
                  · exact List.pairwise_cons.mpr ⟨(fun z hz => by
                      rcases List.mem_cons.mp hz with rfl | hz'
                      · exact h2
                      · cases hz'), List.pairwise_singleton _ _⟩
                  · exact ih r hrest
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  intro r hr
                  rcases List.mem_cons.mp hr with rfl | hrest
                  · exact List.pairwise_singleton _ _
                  · exact ih r hrest

private theorem strictOrdered_mergePairs
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (asc : Bool) (runs : List (List (α × NNReal)))
    (hruns : ∀ r ∈ runs, StrictOrdered (dirRel rel asc) r) :
    ∀ r ∈ mergePairs rel asc runs, StrictOrdered (dirRel rel (!asc)) r := by
  suffices h :
      let f := runs.foldr (mergePairsStep rel asc) (.inl (), [])
      (∀ p, f.1 = .inr p → StrictOrdered (dirRel rel asc) p) ∧
      (∀ r ∈ f.2, StrictOrdered (dirRel rel (!asc)) r) by
    unfold mergePairs
    generalize runs.foldr (mergePairsStep rel asc) (.inl (), []) = f at h ⊢
    rcases f with ⟨pend, out⟩
    cases pend with
    | inl u => cases u; exact h.2
    | inr p =>
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrest
        · exact strictOrdered_revRows rel asc p (h.1 p rfl)
        · exact h.2 r hrest
  induction runs with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons run rest ih =>
      obtain ⟨hp, hout⟩ := ih fun r hr => hruns r (List.Mem.tail _ hr)
      have hrun := hruns run (List.Mem.head _)
      simp only [List.foldr_cons]
      generalize rest.foldr (mergePairsStep rel asc) (.inl (), []) = f at hp hout ⊢
      rcases f with ⟨pend, out⟩
      cases pend with
      | inl u =>
          cases u
          exact ⟨(fun p eq => by cases eq; exact hrun), hout⟩
      | inr p =>
          refine ⟨(fun _ eq => nomatch eq), fun r hr => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrest
          · exact strictOrdered_merge rel htrans htotal asc run p hrun (hp p rfl)
          · exact hout r hrest

private theorem strictOrdered_passStep
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (st : Bool × List (List (α × NNReal)))
    (h : ∀ r ∈ st.2, StrictOrdered (dirRel rel st.1) r) :
    ∀ r ∈ (passStep rel st).2, StrictOrdered (dirRel rel (passStep rel st).1) r := by
  rcases st with ⟨asc, runs⟩
  cases runs with
  | nil => exact h
  | cons r rest =>
      cases rest with
      | nil => exact h
      | cons r2 rest2 => exact strictOrdered_mergePairs rel htrans htotal asc (r :: r2 :: rest2) h

private theorem strictOrdered_runSteps_passStep
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y) :
    ∀ (n : Nat) (st : Bool × List (List (α × NNReal))),
      (∀ r ∈ st.2, StrictOrdered (dirRel rel st.1) r) →
      ∀ r ∈ (runSteps (passStep rel) n st).2,
        StrictOrdered (dirRel rel (runSteps (passStep rel) n st).1) r
  | 0, _, h => h
  | n + 1, st, h =>
      strictOrdered_passStep rel htrans htotal _ (strictOrdered_runSteps_passStep htrans htotal n st h)

private theorem nodup_of_strictOrdered (hirrefl : ∀ x, rel x x = false)
    (asc : Bool) {l : List (α × NNReal)} (h : StrictOrdered (dirRel rel asc) l) :
    (l.map Prod.fst).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hx _ ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
      have hrel := hx b hb
      rw [heq] at hrel
      cases asc <;> rw [dirRel] at hrel <;> simp [hirrefl] at hrel

@[trust_claim] theorem sortCompact_keys_nodup
    (hirrefl : ∀ x, rel x x = false)
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (rows : List (α × NNReal)) :
    ((sortCompact rel rows).map Prod.fst).Nodup := by
  unfold sortCompact
  have hord := strictOrdered_runSteps_passStep rel htrans htotal (initRuns rel rows).length (true, initRuns rel rows)
    (strictOrdered_initRuns rel rows)
  cases hf : (runSteps (passStep rel) (initRuns rel rows).length (true, initRuns rel rows)).2 with
  | nil => exact List.nodup_nil
  | cons r _ =>
      rw [hf] at hord
      exact nodup_of_strictOrdered rel hirrefl _ (hord r (List.Mem.head _))

private theorem mergeStep_keys_subset (asc : Bool)
    (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)) :
    ∀ k, (k ∈ (mergeStep rel asc st).1.map Prod.fst ∨
          k ∈ (mergeStep rel asc st).2.1.map Prod.fst ∨
          k ∈ (mergeStep rel asc st).2.2.map Prod.fst) →
         (k ∈ st.1.map Prod.fst ∨ k ∈ st.2.1.map Prod.fst ∨ k ∈ st.2.2.map Prod.fst) := by
  rcases st with ⟨xs, ys, acc⟩
  intro k hk
  cases xs with
  | nil =>
      cases ys with
      | nil => exact hk
      | cons y yt =>
          simp only [mergeStep, List.map_cons, List.mem_cons] at hk ⊢
          rcases hk with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inr h)
  | cons x xt =>
      cases ys with
      | nil =>
          simp only [mergeStep, List.map_cons, List.mem_cons] at hk ⊢
          rcases hk with h | h | h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inr h)
      | cons y yt =>
          simp only [mergeStep] at hk
          cases h1 : dirRel rel asc x.1 y.1 with
          | true =>
              simp only [h1, ↓reduceIte, List.map_cons, List.mem_cons] at hk ⊢
              rcases hk with h | h | h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inr h)
          | false =>
              simp only [h1, Bool.false_eq_true, ↓reduceIte] at hk
              cases h2 : dirRel rel asc y.1 x.1 with
              | true =>
                  simp only [h2, ↓reduceIte, List.map_cons, List.mem_cons] at hk ⊢
                  rcases hk with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (Or.inr h))
                  · exact Or.inr (Or.inl (Or.inl h))
                  · exact Or.inr (Or.inr h)
              | false =>
                  simp only [h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at hk ⊢
                  rcases hk with h | h | h | h
                  · exact Or.inl (Or.inr h)
                  · exact Or.inr (Or.inl (Or.inr h))
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr (Or.inr h)

private theorem runSteps_mergeStep_keys_subset (asc : Bool) :
    ∀ (n : Nat) (st : List (α × NNReal) × List (α × NNReal) × List (α × NNReal)) (k : α),
      (k ∈ (runSteps (mergeStep rel asc) n st).1.map Prod.fst ∨
       k ∈ (runSteps (mergeStep rel asc) n st).2.1.map Prod.fst ∨
       k ∈ (runSteps (mergeStep rel asc) n st).2.2.map Prod.fst) →
      (k ∈ st.1.map Prod.fst ∨ k ∈ st.2.1.map Prod.fst ∨ k ∈ st.2.2.map Prod.fst)
  | 0, _, _, hk => hk
  | n + 1, st, k, hk =>
      runSteps_mergeStep_keys_subset asc n st k (mergeStep_keys_subset rel asc _ k hk)

private theorem merge_keys_subset (asc : Bool) (xs ys : List (α × NNReal)) :
    ∀ k ∈ (merge rel asc xs ys).map Prod.fst, k ∈ xs.map Prod.fst ∨ k ∈ ys.map Prod.fst := by
  intro k hk
  have := runSteps_mergeStep_keys_subset rel asc (xs.length + ys.length) (xs, ys, []) k (Or.inr (Or.inr hk))
  rcases this with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · cases h

private theorem initRuns_keys_subset (rows : List (α × NNReal)) :
    ∀ r ∈ initRuns rel rows, ∀ k ∈ r.map Prod.fst, k ∈ rows.map Prod.fst := by
  suffices h :
      let f := rows.foldr (initRunsStep rel) (.inl (), [])
      (∀ p, f.1 = .inr p → p.1 ∈ rows.map Prod.fst) ∧
      (∀ r ∈ f.2, ∀ k ∈ r.map Prod.fst, k ∈ rows.map Prod.fst) by
    unfold initRuns
    generalize rows.foldr (initRunsStep rel) (.inl (), []) = f at h ⊢
    rcases f with ⟨pend, runs⟩
    cases pend with
    | inl u => cases u; exact h.2
    | inr p =>
        intro r hr k hk
        rcases List.mem_cons.mp hr with rfl | hrest
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
          exact hk ▸ h.1 p rfl
        · exact h.2 r hrest k hk
  induction rows with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons row rest ih =>
      obtain ⟨hp, hruns⟩ := ih
      simp only [List.foldr_cons]
      generalize rest.foldr (initRunsStep rel) (.inl (), []) = f at hp hruns ⊢
      rcases f with ⟨pend, runs⟩
      cases pend with
      | inl u =>
          cases u
          refine ⟨(fun p eq => by cases eq; exact List.Mem.head _), fun r hr k hk => ?_⟩
          exact List.Mem.tail _ (hruns r hr k hk)
      | inr p =>
          have hp_mem : p.1 ∈ rest.map Prod.fst := hp p rfl
          simp only [initRunsStep]
          cases h1 : rel row.1 p.1 with
          | true =>
              simp only [↓reduceIte]
              refine ⟨(fun _ h => nomatch h), fun r hr k hk => ?_⟩
              rcases List.mem_cons.mp hr with rfl | hrest
              · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl
                · exact List.Mem.head _
                · exact List.Mem.tail _ hp_mem
              · exact List.Mem.tail _ (hruns r hrest k hk)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : rel p.1 row.1 with
              | true =>
                  simp only [↓reduceIte]
                  refine ⟨(fun _ h => nomatch h), fun r hr k hk => ?_⟩
                  rcases List.mem_cons.mp hr with rfl | hrest
                  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
                    rcases hk with rfl | rfl
                    · exact List.Mem.tail _ hp_mem
                    · exact List.Mem.head _
                  · exact List.Mem.tail _ (hruns r hrest k hk)
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine ⟨(fun _ h => nomatch h), fun r hr k hk => ?_⟩
                  rcases List.mem_cons.mp hr with rfl | hrest
                  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
                    exact hk ▸ List.Mem.head _
                  · exact List.Mem.tail _ (hruns r hrest k hk)

private theorem mergePairs_keys_subset (asc : Bool) (runs : List (List (α × NNReal))) :
    ∀ r ∈ mergePairs rel asc runs, ∀ k ∈ r.map Prod.fst,
      ∃ s ∈ runs, k ∈ s.map Prod.fst := by
  suffices h :
      let f := runs.foldr (mergePairsStep rel asc) (.inl (), [])
      (∀ p, f.1 = .inr p → ∀ k ∈ p.map Prod.fst, ∃ s ∈ runs, k ∈ s.map Prod.fst) ∧
      (∀ r ∈ f.2, ∀ k ∈ r.map Prod.fst, ∃ s ∈ runs, k ∈ s.map Prod.fst) by
    unfold mergePairs
    generalize runs.foldr (mergePairsStep rel asc) (.inl (), []) = f at h ⊢
    rcases f with ⟨pend, out⟩
    cases pend with
    | inl u => cases u; exact h.2
    | inr p =>
        intro r hr k hk
        rcases List.mem_cons.mp hr with rfl | hrest
        · rw [revRows_eq_reverse, List.map_reverse, List.mem_reverse] at hk
          exact h.1 p rfl k hk
        · exact h.2 r hrest k hk
  induction runs with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons run rest ih =>
      obtain ⟨hp, hout⟩ := ih
      simp only [List.foldr_cons]
      generalize rest.foldr (mergePairsStep rel asc) (.inl (), []) = f at hp hout ⊢
      rcases f with ⟨pend, out⟩
      cases pend with
      | inl u =>
          cases u
          refine ⟨(fun p eq k hk => by cases eq; exact ⟨run, List.Mem.head _, hk⟩), fun r hr k hk => ?_⟩
          obtain ⟨s, hs, hks⟩ := hout r hr k hk
          exact ⟨s, List.Mem.tail _ hs, hks⟩
      | inr p =>
          refine ⟨(fun _ h => nomatch h), fun r hr k hk => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrest
          · rcases merge_keys_subset rel asc run p k hk with hrun | hp'
            · exact ⟨run, List.Mem.head _, hrun⟩
            · obtain ⟨s, hs, hks⟩ := hp p rfl k hp'
              exact ⟨s, List.Mem.tail _ hs, hks⟩
          · obtain ⟨s, hs, hks⟩ := hout r hrest k hk
            exact ⟨s, List.Mem.tail _ hs, hks⟩

private theorem runSteps_passStep_keys_subset :
    ∀ (n : Nat) (st : Bool × List (List (α × NNReal))) (r : List (α × NNReal)),
      r ∈ (runSteps (passStep rel) n st).2 → ∀ k ∈ r.map Prod.fst, ∃ s ∈ st.2, k ∈ s.map Prod.fst
  | 0, _, r, hr, _, hk => ⟨r, hr, hk⟩
  | n + 1, st, r, hr, k, hk => by
      simp only [runSteps] at hr
      have hstep : ∃ s ∈ (runSteps (passStep rel) n st).2, k ∈ s.map Prod.fst := by
        generalize runSteps (passStep rel) n st = cur at hr
        rcases cur with ⟨asc, runs⟩
        cases runs with
        | nil => cases hr
        | cons r1 rest =>
            cases rest with
            | nil => exact ⟨r, hr, hk⟩
            | cons r2 rest2 => exact mergePairs_keys_subset rel asc (r1 :: r2 :: rest2) r hr k hk
      obtain ⟨s, hs, hks⟩ := hstep
      exact runSteps_passStep_keys_subset n st s hs k hks

@[trust_claim] theorem sortCompact_keys_subset (rows : List (α × NNReal)) :
    (sortCompact rel rows).map Prod.fst ⊆ rows.map Prod.fst := by
  intro k hk
  unfold sortCompact at hk
  cases hf : (runSteps (passStep rel) (initRuns rel rows).length (true, initRuns rel rows)).2 with
  | nil => rw [hf] at hk; cases hk
  | cons r rest =>
      rw [hf] at hk
      obtain ⟨s, hs, hks⟩ := runSteps_passStep_keys_subset rel (initRuns rel rows).length (true, initRuns rel rows) r
        (hf ▸ List.Mem.head _) k hk
      exact initRuns_keys_subset rel rows s hs k hks

@[trust_claim] theorem sortCompact_length_le
    (hirrefl : ∀ x, rel x x = false)
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (htotal : ∀ x y, rel x y = false → rel y x = false → x = y)
    (rows : List (α × NNReal)) (support : List α) (covered : ∀ row ∈ rows, row.1 ∈ support) :
    (sortCompact rel rows).length ≤ support.length := by
  have bounded :=
    (sortCompact_keys_nodup rel hirrefl htrans htotal rows).length_le_of_subset (l₂ := support) ?_
  · simpa only [List.length_map] using bounded
  · intro k hk
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (sortCompact_keys_subset rel rows hk)
    exact covered row hrow

end Semantics

/-! ## First-order λCh compilation of alternating merge-sort compaction -/

section CodeGen

variable {ty : Ty}

abbrev Row (ty : Ty) : Ty := RuntimeTable.Entry ty
abbrev Rows (ty : Ty) : Ty := RuntimeTable.Entries ty
abbrev Runs (ty : Ty) : Ty := ty% List (Rows ty)
abbrev MergeState (ty : Ty) : Ty := ty% {left : Rows ty, right : Rows ty, output : Rows ty}
abbrev RevState (ty : Ty) : Ty := ty% {pending : Rows ty, output : Rows ty}
abbrev InitState (ty : Ty) : Ty := ty% {pending : Option (Row ty), runs : Runs ty}
abbrev PairState (ty : Ty) : Ty := ty% {pending : Option (Rows ty), runs : Runs ty}
abbrev PassState (ty : Ty) : Ty := ty% {ascending : 𝔹, runs : Runs ty}

private theorem rowTotal (total : ty.total = true) : (Row ty).total = true :=
  Bool.and_eq_true_iff.mpr ⟨total, rfl⟩

private theorem rowsTotal (total : ty.total = true) : (Rows ty).total = true :=
  total_list (rowTotal total)

private theorem runsTotal (total : ty.total = true) : (Runs ty).total = true :=
  total_list (rowsTotal total)

private theorem mergeStateTotal (total : ty.total = true) : (MergeState ty).total = true :=
  Bool.and_eq_true_iff.mpr ⟨rowsTotal total, Bool.and_eq_true_iff.mpr ⟨rowsTotal total, rowsTotal total⟩⟩

private theorem revStateTotal (total : ty.total = true) : (RevState ty).total = true :=
  Bool.and_eq_true_iff.mpr ⟨rowsTotal total, rowsTotal total⟩

private theorem initStateTotal (total : ty.total = true) : (InitState ty).total = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rowTotal total⟩, runsTotal total⟩

private theorem pairStateTotal (total : ty.total = true) : (PairState ty).total = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rowsTotal total⟩, runsTotal total⟩

private theorem passStateTotal (total : ty.total = true) : (PassState ty).total = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, runsTotal total⟩

noncomputable def encRows (rs : List (ty.denote base × NNReal)) : (Rows ty).denote base :=
  ListLaw.denoteEncode base (Row ty) rs

noncomputable def decRows (v : (Rows ty).denote base) : List (ty.denote base × NNReal) :=
  ListLaw.denoteDecode base (Row ty) v

noncomputable def encRuns (rs : List (List (ty.denote base × NNReal))) : (Runs ty).denote base :=
  ListLaw.denoteEncode base (Rows ty) (rs.map encRows)

noncomputable def decRuns (v : (Runs ty).denote base) : List (List (ty.denote base × NNReal)) :=
  (ListLaw.denoteDecode base (Rows ty) v).map decRows

private theorem decRows_encRows (rs : List (ty.denote base × NNReal)) :
    decRows (encRows rs) = rs :=
  ListLaw.denoteDecode_encode base (Row ty) rs

private theorem encRows_decRows (v : (Rows ty).denote base) :
    encRows (decRows v) = v :=
  ListLaw.denoteEncode_decode base (Row ty) v

private theorem decRuns_encRuns (rs : List (List (ty.denote base × NNReal))) :
    decRuns (encRuns rs) = rs := by
  unfold decRuns encRuns
  rw [ListLaw.denoteDecode_encode, List.map_map]
  have hid : decRows ∘ encRows = @id (List (ty.denote base × NNReal)) := funext decRows_encRows
  rw [hid, List.map_id]

private theorem encRuns_decRuns (v : (Runs ty).denote base) :
    encRuns (decRuns v) = v := by
  unfold decRuns encRuns
  rw [List.map_map]
  have hid : encRows ∘ decRows = @id ((Rows ty).denote base) := funext encRows_decRows
  rw [hid, List.map_id, ListLaw.denoteEncode_decode]

def dirLtCode {context : Ctx} (order : Order ty) (asc : Val context .bool)
    (a b : Val context ty) : Val context .bool := ch% if asc then order.lt a b else order.lt b a

theorem dirLtCode_pure {context : Ctx} (order : Order ty)
    {asc : Val context .bool} {a b : Val context ty}
    (ascP : Syntax.Core.Pure asc) (aP : Syntax.Core.Pure a) (bP : Syntax.Core.Pure b) :
    Syntax.Core.Pure (dirLtCode order asc a b) := by
  have c1 := order.pure aP bP
  have c2 := order.pure bP aP
  simp only [Syntax.Core.Pure] at ascP c1 c2 ⊢
  simp [dirLtCode, Phrase.admitted, ascP, c1, c2]

theorem dirLtCode_eval {context : Ctx} (order : Order ty)
    {asc : Val context .bool} {a b : Val context ty}
    (ascP : Syntax.Core.Pure asc) (aP : Syntax.Core.Pure a) (bP : Syntax.Core.Pure b) (input : Env base context) :
    (dirLtCode order asc a b).eval base (dirLtCode_pure order ascP aP bP) input =
      dirRel order.rel (asc.eval base ascP input) (a.eval base aP input) (b.eval base bP input) := by
  simp only [dirLtCode, phrase_eval]
  rw [order.eval aP bP input, order.eval bP aP input]
  cases asc.eval base ascP input <;> rfl

private theorem runSteps_add {β : Type} (step : β → β) (a b : Nat) (s : β) :
    runSteps step b (runSteps step a s) = runSteps step (a + b) s := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg step ih

def mergeStepCode {context : Ctx} (order : Order ty) (asc : Val context .bool)
    (st : Val context (MergeState ty)) : Val context (MergeState ty) :=
  ch% let state := st
      match listView state.left with
      | none =>
          match listView state.right with
          | none => state
          | some y => ([], y.2, y.1 :: state.output)
      | some x =>
          match listView state.right with
          | none => (x.2, [], x.1 :: state.output)
          | some y =>
              if dirLtCode order asc x.1.value y.1.value then
                (x.2, state.right, x.1 :: state.output)
              else if dirLtCode order asc y.1.value x.1.value then
                (state.left, y.2, y.1 :: state.output)
              else
                (x.2, y.2, (x.1.value, x.1.weight + y.1.weight) :: state.output)

theorem mergeStepCode_pure {context : Ctx} (order : Order ty) (total : ty.total = true)
    {asc : Val context .bool} {st : Val context (MergeState ty)}
    (ascP : Syntax.Core.Pure asc) (stP : Syntax.Core.Pure st) : Syntax.Core.Pure (mergeStepCode order asc st) := by
  have rT := rowTotal total
  have rsT := rowsTotal total
  have msT := mergeStateTotal total
  have prT := total_product rT rsT
  have rs2T := total_product rsT rsT
  have ascW : Syntax.Core.Pure (ch% _, _, _ ⊢ asc :
      (context, MergeState ty, Row ty × Rows ty, Row ty × Rows ty) ⊢ 𝔹) :=
    (Phrase.admitted_rename _ _).trans ascP
  have xkP : Syntax.Core.Pure (.projectFirst (.projectFirst (.var (.tail .head))) :
      Val (.product (Row ty) (Rows ty) :: .product (Row ty) (Rows ty) :: MergeState ty :: context) ty) :=
    by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT, rsT, prT]
  have ykP : Syntax.Core.Pure (.projectFirst (.projectFirst (.var .head)) :
      Val (.product (Row ty) (Rows ty) :: .product (Row ty) (Rows ty) :: MergeState ty :: context) ty) :=
    by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT, rsT, prT]
  have lt1 := dirLtCode_pure order ascW xkP ykP
  have lt2 := dirLtCode_pure order ascW ykP xkP
  have nilP := List.nilValue_pure (context := .product (Row ty) (Rows ty) :: .unit :: MergeState ty :: context) rT
  have nilP2 := List.nilValue_pure (context := .unit :: .product (Row ty) (Rows ty) :: MergeState ty :: context) rT
  simp only [Syntax.Core.Pure] at ascP stP lt1 lt2 nilP nilP2 ⊢
  simp [mergeStepCode, Phrase.admitted, total, total_nnreal,
    rT, rsT, msT, prT, rs2T, stP, lt1, lt2, nilP, nilP2, consValue_admitted, viewValue_admitted]

theorem mergeStepCode_eval {context : Ctx} (order : Order ty) (total : ty.total = true)
    {asc : Val context .bool} {st : Val context (MergeState ty)}
    (ascP : Syntax.Core.Pure asc) (stP : Syntax.Core.Pure st) (input : Env base context) :
    (mergeStepCode order asc st).eval base (mergeStepCode_pure order total ascP stP) input =
      let cur := st.eval base stP input
      let next := mergeStep order.rel (asc.eval base ascP input)
        (decRows cur.1, decRows cur.2.1, decRows cur.2.2)
      (encRows next.1, encRows next.2.1, encRows next.2.2) := by
  generalize mergeStepCode_pure order total ascP stP = hP
  unfold mergeStepCode at hP ⊢
  simp only [phrase_eval, Ty.share]
  rw [ListLaw.eval_viewValue]
  simp only [phrase_eval, Var.get]
  generalize st.eval base stP input = cur
  cases hxs : ListLaw.denoteDecode base (Row ty) cur.1 with
  | nil =>
      have hxs' : decRows cur.1 = [] := hxs
      rw [hxs']
      simp only []
      rw [ListLaw.eval_viewValue]
      simp only [phrase_eval, Var.get]
      cases hys : ListLaw.denoteDecode base (Row ty) cur.2.1 with
      | nil =>
          have hys' : decRows cur.2.1 = [] := hys
          rw [hys']
          simp only [phrase_eval, mergeStep]
          exact Prod.ext (by rw [← hxs', encRows_decRows])
            (Prod.ext (by rw [← hys', encRows_decRows]) (encRows_decRows _).symm)
      | cons y yt =>
          have hys' : decRows cur.2.1 = y :: yt := hys
          rw [hys']
          simp only [phrase_eval, Var.get, mergeStep, ListLaw.eval_nilValue, ListLaw.eval_consValue]
          exact Prod.ext rfl (Prod.ext rfl (by simp [encRows, decRows]))
  | cons x xt =>
      have hxs' : decRows cur.1 = x :: xt := hxs
      rw [hxs']
      simp only []
      rw [ListLaw.eval_viewValue]
      simp only [phrase_eval, Var.get]
      cases hys : ListLaw.denoteDecode base (Row ty) cur.2.1 with
      | nil =>
          have hys' : decRows cur.2.1 = [] := hys
          rw [hys']
          simp only [phrase_eval, Var.get, mergeStep, ListLaw.eval_nilValue, ListLaw.eval_consValue]
          exact Prod.ext rfl (Prod.ext rfl (by simp [encRows, decRows]))
      | cons y yt =>
          have hys' : decRows cur.2.1 = y :: yt := hys
          rw [hys']
          simp only [phrase_eval, mergeStep]
          have rT := rowTotal total
          have rsT := rowsTotal total
          have prT := total_product rT rsT
          have ascW : Syntax.Core.Pure (ch% _, _, _ ⊢ asc :
              (context, MergeState ty, Row ty × Rows ty, Row ty × Rows ty) ⊢ 𝔹) :=
            (Phrase.admitted_rename _ _).trans ascP
          have xkP : Syntax.Core.Pure (.projectFirst (.projectFirst (.var (.tail .head))) :
              Val (.product (Row ty) (Rows ty) :: .product (Row ty) (Rows ty) :: MergeState ty :: context) ty) :=
            by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT, rsT, prT]
          have ykP : Syntax.Core.Pure (.projectFirst (.projectFirst (.var .head)) :
              Val (.product (Row ty) (Rows ty) :: .product (Row ty) (Rows ty) :: MergeState ty :: context) ty) :=
            by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT, rsT, prT]
          rw [dirLtCode_eval order ascW xkP ykP, dirLtCode_eval order ascW ykP xkP]
          simp only [phrase_eval, Var.get, Phrase.eval_rename, JDen.comap,
            Syntax.Binding.Renaming.eval_skip, Syntax.Binding.Renaming.eval_weaken]
          cases h1 : dirRel order.rel (asc.eval base ascP input) x.1 y.1 with
          | true =>
              simp only [↓reduceIte, ListLaw.eval_consValue]
              exact Prod.ext rfl (Prod.ext (by rw [← hys', encRows_decRows]) (by simp [encRows, decRows, phrase_eval, Var.get]))
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases h2 : dirRel order.rel (asc.eval base ascP input) y.1 x.1 with
              | true =>
                  simp only [↓reduceIte, ListLaw.eval_consValue]
                  exact Prod.ext (by rw [← hxs', encRows_decRows]) (Prod.ext rfl (by simp [encRows, decRows, phrase_eval, Var.get]))
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, ListLaw.eval_consValue]
                  exact Prod.ext rfl (Prod.ext rfl (by simp [encRows, decRows, phrase_eval, Var.get, BinaryOp.eval]; rfl))

def mergeCode {context : Ctx} (order : Order ty) (asc : Val context .bool)
    (xs ys : Val context (Rows ty)) : Val context (Rows ty) :=
  let step : context ⊢ Row ty → MergeState ty → MergeState ty :=
    ch% fun _ state => mergeStepCode order asc state
  let start : context ⊢ MergeState ty := ch% {left := xs, right := ys, output := []}
  ch% (foldr step (foldr step start xs) ys).output

theorem mergeCode_pure {context : Ctx} (order : Order ty) (total : ty.total = true)
    {asc : Val context .bool} {xs ys : Val context (Rows ty)}
    (ascP : Syntax.Core.Pure asc) (xsP : Syntax.Core.Pure xs) (ysP : Syntax.Core.Pure ys) :
    Syntax.Core.Pure (mergeCode order asc xs ys) := by
  have rT := rowTotal total
  have rsT := rowsTotal total
  have msT := mergeStateTotal total
  have arrT := total_arrow msT msT
  let direction : (context, Row ty, MergeState ty) ⊢ 𝔹 := ch% _, _ ⊢ asc
  have directionP : Syntax.Core.Pure direction := (Phrase.admitted_rename _ _).trans ascP
  have bodyP := mergeStepCode_pure order total directionP
    (st := (.var .head : Val (MergeState ty :: Row ty :: context) (MergeState ty))) msT
  have stepP : Syntax.Core.Pure (.lam (.lam (mergeStepCode order direction (.var .head))) :
      Val context (.arrow (Row ty) (.arrow (MergeState ty) (MergeState ty)))) := by
    simp only [Syntax.Core.Pure] at bodyP ⊢
    simp [Phrase.admitted, rT, msT, arrT, bodyP]
  have initP : Syntax.Core.Pure (.pair xs (.pair ys List.nilValue) : Val context (MergeState ty)) := by
    have nilP := List.nilValue_pure (context := context) rT
    simp only [Syntax.Core.Pure] at xsP ysP nilP ⊢
    simp [Phrase.admitted, xsP, ysP, nilP]
  have afterXsP := List.foldValue_pure stepP initP xsP
  have foldedP := List.foldValue_pure stepP afterXsP ysP
  have rs2T := total_product rsT rsT
  simp only [Syntax.Core.Pure, direction] at foldedP ⊢
  simp [mergeCode, Phrase.admitted, rsT, rs2T, foldedP]

theorem mergeCode_eval {context : Ctx} (order : Order ty) (total : ty.total = true)
    {asc : Val context .bool} {xs ys : Val context (Rows ty)}
    (ascP : Syntax.Core.Pure asc) (xsP : Syntax.Core.Pure xs) (ysP : Syntax.Core.Pure ys) (input : Env base context) :
    (mergeCode order asc xs ys).eval base (mergeCode_pure order total ascP xsP ysP) input =
      encRows (merge order.rel (asc.eval base ascP input)
        (decRows (xs.eval base xsP input)) (decRows (ys.eval base ysP input))) := by
  have rT := rowTotal total
  have msT := mergeStateTotal total
  have arrT := total_arrow msT msT
  let direction : (context, Row ty, MergeState ty) ⊢ 𝔹 := ch% _, _ ⊢ asc
  have directionP : Syntax.Core.Pure direction := (Phrase.admitted_rename _ _).trans ascP
  have bodyP := mergeStepCode_pure order total directionP
    (st := (.var .head : Val (MergeState ty :: Row ty :: context) (MergeState ty))) msT
  have stepP : Syntax.Core.Pure (.lam (.lam (mergeStepCode order direction (.var .head))) :
      Val context (.arrow (Row ty) (.arrow (MergeState ty) (MergeState ty)))) := by
    simp only [Syntax.Core.Pure] at bodyP ⊢
    simp [Phrase.admitted, rT, msT, arrT, bodyP]
  have initP : Syntax.Core.Pure (.pair xs (.pair ys List.nilValue) : Val context (MergeState ty)) := by
    have nilP := List.nilValue_pure (context := context) rT
    simp only [Syntax.Core.Pure] at xsP ysP nilP ⊢
    simp [Phrase.admitted, xsP, ysP, nilP]
  have afterXsP := List.foldValue_pure stepP initP xsP
  generalize mergeCode_pure order total ascP xsP ysP = hP
  unfold mergeCode at hP ⊢
  simp only [phrase_eval]
  rw [ListLaw.eval_foldValue (stepPure := stepP) (initialPure := afterXsP) (valuesPure := ysP)]
  rw [ListLaw.eval_foldValue (stepPure := stepP) (initialPure := initP) (valuesPure := xsP)]
  simp only [phrase_eval, Ty.share]
  have hstep : ∀ (l : List (ty.denote base × NNReal)) (s : (MergeState ty).denote base),
      (l.foldr (fun row acc =>
        (mergeStepCode order direction (.var .head)).eval base bodyP
          (acc, row, input)) s) =
      let r := runSteps (mergeStep order.rel (asc.eval base ascP input)) l.length
        (decRows s.1, decRows s.2.1, decRows s.2.2)
      (encRows r.1, encRows r.2.1, encRows r.2.2) := by
    intro l
    induction l with
    | nil =>
        intro s
        simp only [List.foldr_nil, List.length_nil, runSteps]
        exact Prod.ext (encRows_decRows _).symm (Prod.ext (encRows_decRows _).symm (encRows_decRows _).symm)
    | cons _ rest ih =>
        intro s
        rw [List.foldr_cons, ih, mergeStepCode_eval order total directionP
          (st := (.var .head : Val (MergeState ty :: Row ty :: context) (MergeState ty))) msT]
        simp only [phrase_eval, Var.get, direction, Phrase.eval_rename, JDen.comap,
          Syntax.Binding.Renaming.eval_skip, Syntax.Binding.Renaming.eval_weaken,
          decRows_encRows, List.length_cons, runSteps]
  rw [hstep, hstep]
  simp only [decRows_encRows]
  have heta : ∀ {α β γ : Type} (p : α × β × γ), (p.1, p.2.1, p.2.2) = p := fun _ => rfl
  rw [heta, runSteps_add]
  simp only [merge, encRows, decRows, ListLaw.eval_nilValue, ListLaw.denoteDecode_encode]

abbrev reverseRow {context : Ctx} :
    (context, Row ty, RevState ty) ⊢ RevState ty :=
  ch% _, state ⊢
    match listView state.pending with
    | none => state
    | some row => (row.2, row.1 :: state.output)

def revRowsCode {context : Ctx} (xs : Val context (Rows ty)) : Val context (Rows ty) :=
  let body := reverseRow (ty := ty) (context := context)
  let step : context ⊢ Row ty → RevState ty → RevState ty :=
    ch% fun item state => body item state
  ch% (foldr step (xs, []) xs).output

theorem revRowsCode_pure {context : Ctx} (total : ty.total = true)
    {xs : Val context (Rows ty)} (xsP : Syntax.Core.Pure xs) : Syntax.Core.Pure (revRowsCode xs) := by
  have rT := rowTotal total
  have rsT := rowsTotal total
  have rvT := revStateTotal total
  have prT := total_product rT rsT
  have arrT := total_arrow rvT rvT
  have stepP : Syntax.Core.Pure (.lam (.lam (reverseRow (ty := ty) (context := context)))) := by
    simp [Syntax.Core.Pure, Phrase.admitted, rT, rsT, rvT, prT, arrT, consValue_admitted, viewValue_admitted]
  have initP : Syntax.Core.Pure (.pair xs List.nilValue : Val context (RevState ty)) := by
    have nilP := List.nilValue_pure (context := context) rT
    simp only [Syntax.Core.Pure] at xsP nilP ⊢
    simp [Phrase.admitted, xsP, nilP]
  have foldedP := List.foldValue_pure stepP initP xsP
  simp only [Syntax.Core.Pure] at foldedP ⊢
  simp [revRowsCode, Phrase.admitted, rsT, foldedP]

theorem revRowsCode_eval {context : Ctx} (total : ty.total = true)
    {xs : Val context (Rows ty)} (xsP : Syntax.Core.Pure xs) (input : Env base context) :
    (revRowsCode xs).eval base (revRowsCode_pure total xsP) input =
      encRows (revRows (decRows (xs.eval base xsP input))) := by
  have rT := rowTotal total
  have rsT := rowsTotal total
  have rvT := revStateTotal total
  have prT := total_product rT rsT
  have arrT := total_arrow rvT rvT
  let body := reverseRow (ty := ty) (context := context)
  have bodyP : Syntax.Core.Pure body := by
    simp [body, Syntax.Core.Pure, Phrase.admitted, rT, rsT, rvT, prT, consValue_admitted, viewValue_admitted]
  have stepP : Syntax.Core.Pure (.lam (.lam body) :
      Val context (.arrow (Row ty) (.arrow (RevState ty) (RevState ty)))) := by
    simp only [Syntax.Core.Pure] at bodyP ⊢
    simp only [Phrase.admitted, rT, rvT, arrT, Bool.true_and, bodyP]
  have initP : Syntax.Core.Pure (.pair xs List.nilValue : Val context (RevState ty)) := by
    have nilP := List.nilValue_pure (context := context) rT
    simp only [Syntax.Core.Pure] at xsP nilP ⊢
    simp [Phrase.admitted, xsP, nilP]
  generalize revRowsCode_pure total xsP = hP
  unfold revRowsCode at hP ⊢
  simp only [phrase_eval]
  rw [ListLaw.eval_foldValue (stepPure := stepP) (initialPure := initP) (valuesPure := xsP)]
  have hlam : (Val.lam (Val.lam body)).eval base stepP input =
      (fun row acc => body.eval base bodyP (acc, row, input)) := by
    funext row acc
    generalize body = b at bodyP stepP
    simp only [phrase_eval, Ty.share]
  have hinit : (Phrase.pair xs List.nilValue : Val context (RevState ty)).eval base initP input =
      (xs.eval base xsP input, encRows []) := by
    simp only [phrase_eval, ListLaw.eval_nilValue, encRows]
  rw [hlam, hinit]
  have hstep : ∀ (l : List (ty.denote base × NNReal)) (s : (RevState ty).denote base),
      (l.foldr (fun row acc => body.eval base bodyP (acc, row, input)) s) =
      let r := runSteps revStep l.length (decRows s.1, decRows s.2)
      (encRows r.1, encRows r.2) := by
    intro l
    induction l with
    | nil =>
        intro s
        simp only [List.foldr_nil, List.length_nil, runSteps]
        exact Prod.ext (encRows_decRows _).symm (encRows_decRows _).symm
    | cons _ rest ih =>
        intro s
        rw [List.foldr_cons, ih]
        simp only [body, phrase_eval]
        rw [ListLaw.eval_viewValue]
        simp only [phrase_eval, Var.get, encRows, ListLaw.denoteDecode_encode, List.length_cons, runSteps]
        generalize runSteps revStep rest.length (decRows s.1, decRows s.2) = r
        rcases r with ⟨r1, r2⟩
        cases r1 with
        | nil => rfl
        | cons x xt =>
            simp only [revStep, phrase_eval, Var.get, ListLaw.eval_consValue, ListLaw.denoteDecode_encode]
  rw [hstep]
  simp only [revRows, decRows, encRows, ListLaw.denoteDecode_encode]

abbrev startRun {context : Ctx} (order : Order ty) :
    (context, Row ty, InitState ty) ⊢ InitState ty :=
  ch% row, state ⊢
    match state.pending with
    | none => (some row, state.runs)
    | some next =>
        if order.lt row.value next.value then (none, [row, next] :: state.runs)
        else if order.lt next.value row.value then (none, [next, row] :: state.runs)
        else (none, [(row.value, row.weight + next.weight)] :: state.runs)

def initRunsCode {context : Ctx} (order : Order ty) (rows : Val context (Rows ty)) :
    Val context (Runs ty) :=
  let body := startRun (ty := ty) (context := context) order
  let step : context ⊢ Row ty → InitState ty → InitState ty :=
    ch% fun row state => body row state
  ch% let state := foldr step (none, []) rows
      match state.pending with
      | none => state.runs
      | some row => [row] :: state.runs

theorem initRunsCode_pure {context : Ctx} (order : Order ty) (total : ty.total = true)
    {rows : Val context (Rows ty)} (rowsP : Syntax.Core.Pure rows) : Syntax.Core.Pure (initRunsCode order rows) := by
  have rT := rowTotal total
  have rsT := rowsTotal total
  have runsT := runsTotal total
  have isT := initStateTotal total
  have sT := total_sum total_unit rT
  have arrT := total_arrow isT isT
  have rkP : Syntax.Core.Pure (.projectFirst (.var (.tail (.tail .head))) :
      Val (Row ty :: InitState ty :: Row ty :: context) ty) :=
    by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT]
  have pkP : Syntax.Core.Pure (.projectFirst (.var .head) :
      Val (Row ty :: InitState ty :: Row ty :: context) ty) :=
    by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT]
  have lt1 := order.pure rkP pkP
  have lt2 := order.pure pkP rkP
  have nilR1 := List.nilValue_pure (context := Row ty :: InitState ty :: Row ty :: context) rT
  have nilR2 := List.nilValue_pure (context := Row ty :: InitState ty :: context) rT
  have nilRuns := List.nilValue_pure (context := context) rsT
  unfold initRunsCode
  simp only [Syntax.Core.Pure, Phrase.admitted, isT, runsT, sT, rT, nilR2, consValue_admitted,
    Bool.true_and, Bool.and_true]
  apply List.foldValue_pure
  · simp only [Syntax.Core.Pure] at lt1 lt2 nilR1 ⊢
    simp [Phrase.admitted, total, total_nnreal, total_unit, rT, runsT, sT, isT, arrT, lt1, lt2, nilR1, consValue_admitted]
  · simp only [Syntax.Core.Pure] at nilRuns ⊢
    simp [Phrase.admitted, total_unit, rT, nilRuns]
  · exact rowsP

theorem initRunsCode_eval {context : Ctx} (order : Order ty) (total : ty.total = true)
    {rows : Val context (Rows ty)} (rowsP : Syntax.Core.Pure rows) (input : Env base context) :
    (initRunsCode order rows).eval base (initRunsCode_pure order total rowsP) input =
      encRuns (initRuns order.rel (decRows (rows.eval base rowsP input))) := by
  have rT := rowTotal total
  have rsT := rowsTotal total
  have runsT := runsTotal total
  have isT := initStateTotal total
  have sT := total_sum total_unit rT
  have arrT := total_arrow isT isT
  have rkP : Syntax.Core.Pure (.projectFirst (.var (.tail (.tail .head))) :
      Val (Row ty :: InitState ty :: Row ty :: context) ty) :=
    by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT]
  have pkP : Syntax.Core.Pure (.projectFirst (.var .head) :
      Val (Row ty :: InitState ty :: Row ty :: context) ty) :=
    by simp [Syntax.Core.Pure, Phrase.admitted, total, total_nnreal, rT]
  have lt1 := order.pure rkP pkP
  have lt2 := order.pure pkP rkP
  have nilR1 := List.nilValue_pure (context := Row ty :: InitState ty :: Row ty :: context) rT
  have nilRuns := List.nilValue_pure (context := context) rsT
  let body := startRun (ty := ty) (context := context) order
  have bodyP : Syntax.Core.Pure body := by
    simp only [Syntax.Core.Pure] at lt1 lt2 nilR1 ⊢
    simp [body, Phrase.admitted, total, total_nnreal, total_unit, rT, runsT, sT, isT,
      lt1, lt2, nilR1, consValue_admitted]
  have stepP : Syntax.Core.Pure (.lam (.lam body) :
      Val context (.arrow (Row ty) (.arrow (InitState ty) (InitState ty)))) := by
    simp only [Syntax.Core.Pure] at bodyP ⊢
    simp only [Phrase.admitted, rT, isT, arrT, Bool.true_and, bodyP]
  have initP : Syntax.Core.Pure (.pair (.inl .unit) List.nilValue : Val context (InitState ty)) := by
    simp only [Syntax.Core.Pure] at nilRuns ⊢
    simp [Phrase.admitted, total_unit, rT, nilRuns]
  generalize initRunsCode_pure order total rowsP = hP
  unfold initRunsCode at hP ⊢
  simp only [phrase_eval, Ty.share]
  rw [ListLaw.eval_foldValue (stepPure := stepP) (initialPure := initP) (valuesPure := rowsP)]
  have hlam : (Val.lam (Val.lam body)).eval base stepP input =
      (fun row acc => body.eval base bodyP (acc, row, input)) := by
    funext row acc
    generalize body = b at bodyP stepP
    simp only [phrase_eval, Ty.share]
  have hinit : (Phrase.pair (.inl .unit) List.nilValue : Val context (InitState ty)).eval base initP input =
      (Sum.inl (), ListLaw.denoteEncode base (Rows ty) []) := by
    simp only [phrase_eval, ListLaw.eval_nilValue]
  rw [hlam, hinit]
  have hfold : ∀ (l : List (ty.denote base × NNReal)),
      l.foldr (fun row acc => body.eval base bodyP (acc, row, input))
        (Sum.inl (), ListLaw.denoteEncode base (Rows ty) []) =
      let f := l.foldr (initRunsStep order.rel) (.inl (), [])
      (f.1, encRuns f.2) := by
    intro l
    induction l with
    | nil => rfl
    | cons row rest ih =>
        rw [List.foldr_cons, ih]
        simp only [List.foldr_cons]
        generalize rest.foldr (initRunsStep order.rel) (.inl (), []) = f
        rcases f with ⟨pend, runs⟩
        cases pend with
        | inl u =>
            cases u
            simp only [body, initRunsStep, phrase_eval, Var.get]
        | inr p =>
            simp only [body, initRunsStep, phrase_eval, Var.get]
            rw [order.eval rkP pkP, order.eval pkP rkP]
            simp only [phrase_eval, Var.get]
            cases h1 : order.rel row.1 p.1 with
            | true =>
                simp only [↓reduceIte, ListLaw.eval_consValue, ListLaw.eval_nilValue,
                  encRuns, ListLaw.denoteDecode_encode, phrase_eval, Var.get]
                rfl
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases h2 : order.rel p.1 row.1 with
                | true =>
                    simp only [↓reduceIte, ListLaw.eval_consValue, ListLaw.eval_nilValue,
                      encRuns, ListLaw.denoteDecode_encode, phrase_eval, Var.get]
                    rfl
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ListLaw.eval_consValue, ListLaw.eval_nilValue,
                      encRuns, ListLaw.denoteDecode_encode, phrase_eval, Var.get, BinaryOp.eval]
                    rfl
  rw [hfold]
  unfold initRuns
  dsimp only [decRows]
  generalize (ListLaw.denoteDecode base (Row ty) (rows.eval base rowsP input)).foldr
    (initRunsStep order.rel) (.inl (), []) = f
  rcases f with ⟨pend, runs⟩
  simp only [phrase_eval, Var.get]
  cases pend with
  | inl u => cases u; simp only [phrase_eval]
  | inr p =>
      simp only [phrase_eval, Var.get, ListLaw.eval_consValue, ListLaw.eval_nilValue,
        encRuns, ListLaw.denoteDecode_encode]
      rfl

abbrev mergeRun {context : Ctx} (order : Order ty) (asc : context ⊢ 𝔹) :
    (context, Rows ty, PairState ty) ⊢ PairState ty :=
  ch% run, state ⊢
    match state.pending with
    | none => (some run, state.runs)
    | some next => (none, mergeCode order asc run next :: state.runs)

def mergePairsCode {context : Ctx} (order : Order ty) (asc : Val context .bool)
    (runs : Val context (Runs ty)) : Val context (Runs ty) :=
  let body := mergeRun (ty := ty) (context := context) order asc
  let step : context ⊢ Rows ty → PairState ty → PairState ty :=
    ch% fun run state => body run state
  ch% let state := foldr step (none, []) runs
      match state.pending with
      | none => state.runs
      | some run => revRowsCode run :: state.runs

theorem mergePairsCode_pure {context : Ctx} (order : Order ty) (total : ty.total = true)
    {asc : Val context .bool} {runs : Val context (Runs ty)}
    (ascP : Syntax.Core.Pure asc) (runsP : Syntax.Core.Pure runs) : Syntax.Core.Pure (mergePairsCode order asc runs) := by
  have rsT := rowsTotal total
  have runsT := runsTotal total
  have psT := pairStateTotal total
  have sT := total_sum total_unit rsT
  have arrT := total_arrow psT psT
  let direction : (context, Rows ty, PairState ty, Rows ty) ⊢ 𝔹 := ch% _, _, _ ⊢ asc
  have directionP : Syntax.Core.Pure direction := (Phrase.admitted_rename _ _).trans ascP
  have mergedP := mergeCode_pure order total directionP
    (xs := (.var (.tail (.tail .head)) : Val (Rows ty :: PairState ty :: Rows ty :: context) (Rows ty)))
    (ys := (.var .head)) rsT rsT
  have revP := revRowsCode_pure total
    (xs := (.var .head : Val (Rows ty :: PairState ty :: context) (Rows ty))) rsT
  have nilRuns := List.nilValue_pure (context := context) rsT
  unfold mergePairsCode
  simp only [Syntax.Core.Pure] at revP ⊢
  simp only [Phrase.admitted, psT, runsT, sT, revP, consValue_admitted, Bool.true_and, Bool.and_true]
  apply List.foldValue_pure
  · simp only [Syntax.Core.Pure, direction] at mergedP ⊢
    simp [Phrase.admitted, total_unit, rsT, runsT, sT, psT, arrT, mergedP, consValue_admitted]
  · simp only [Syntax.Core.Pure] at nilRuns ⊢
    simp [Phrase.admitted, total_unit, rsT, nilRuns]
  · exact runsP

theorem mergePairsCode_eval {context : Ctx} (order : Order ty) (total : ty.total = true)
    {asc : Val context .bool} {runs : Val context (Runs ty)}
    (ascP : Syntax.Core.Pure asc) (runsP : Syntax.Core.Pure runs) (input : Env base context) :
    (mergePairsCode order asc runs).eval base (mergePairsCode_pure order total ascP runsP) input =
      encRuns (mergePairs order.rel (asc.eval base ascP input)
        (decRuns (runs.eval base runsP input))) := by
  have rsT := rowsTotal total
  have runsT := runsTotal total
  have psT := pairStateTotal total
  have sT := total_sum total_unit rsT
  have arrT := total_arrow psT psT
  let direction : (context, Rows ty, PairState ty, Rows ty) ⊢ 𝔹 := ch% _, _, _ ⊢ asc
  have directionP : Syntax.Core.Pure direction := (Phrase.admitted_rename _ _).trans ascP
  have mergedP := mergeCode_pure order total directionP
    (xs := (.var (.tail (.tail .head)) : Val (Rows ty :: PairState ty :: Rows ty :: context) (Rows ty)))
    (ys := (.var .head)) rsT rsT
  have nilRuns := List.nilValue_pure (context := context) rsT
  let body := mergeRun (ty := ty) (context := context) order asc
  have bodyP : Syntax.Core.Pure body := by
    simp only [Syntax.Core.Pure, direction] at mergedP ⊢
    simp [body, Phrase.admitted, total_unit, rsT, runsT, sT, psT, mergedP, consValue_admitted]
  have stepP : Syntax.Core.Pure (.lam (.lam body) :
      Val context (.arrow (Rows ty) (.arrow (PairState ty) (PairState ty)))) := by
    simp only [Syntax.Core.Pure] at bodyP ⊢
    simp only [Phrase.admitted, rsT, psT, arrT, Bool.true_and, bodyP]
  have initP : Syntax.Core.Pure (.pair (.inl .unit) List.nilValue : Val context (PairState ty)) := by
    simp only [Syntax.Core.Pure] at nilRuns ⊢
    simp [Phrase.admitted, total_unit, rsT, nilRuns]
  generalize mergePairsCode_pure order total ascP runsP = hP
  unfold mergePairsCode at hP ⊢
  simp only [phrase_eval, Ty.share]
  rw [ListLaw.eval_foldValue (stepPure := stepP) (initialPure := initP) (valuesPure := runsP)]
  have hlam : (Val.lam (Val.lam body)).eval base stepP input =
      (fun run acc => body.eval base bodyP (acc, run, input)) := by
    funext run acc
    generalize body = b at bodyP stepP
    simp only [phrase_eval, Ty.share]
  have hinit : (Phrase.pair (.inl .unit) List.nilValue : Val context (PairState ty)).eval base initP input =
      (Sum.inl (), ListLaw.denoteEncode base (Rows ty) []) := by
    simp only [phrase_eval, ListLaw.eval_nilValue]
  rw [hlam, hinit]
  have hfold : ∀ (l : List ((Rows ty).denote base)),
      l.foldr (fun run acc => body.eval base bodyP (acc, run, input))
        (Sum.inl (), ListLaw.denoteEncode base (Rows ty) []) =
      let f := (l.map decRows).foldr (mergePairsStep order.rel (asc.eval base ascP input)) (.inl (), [])
      (match f.1 with | .inl () => .inl () | .inr p => .inr (encRows p), encRuns f.2) := by
    intro l
    induction l with
    | nil => rfl
    | cons run rest ih =>
        rw [List.foldr_cons, ih]
        simp only [List.map_cons, List.foldr_cons]
        generalize (rest.map decRows).foldr (mergePairsStep order.rel (asc.eval base ascP input)) (.inl (), []) = f
        rcases f with ⟨pend, out⟩
        cases pend with
        | inl u =>
            cases u
            simp only [body, mergePairsStep, phrase_eval, Var.get]
            exact Prod.ext (congrArg Sum.inr (encRows_decRows run).symm) rfl
        | inr p =>
            simp only [body, mergePairsStep, phrase_eval, Var.get, ListLaw.eval_consValue]
            rw [mergeCode_eval order total directionP
              (xs := (.var (.tail (.tail .head)) : Val (Rows ty :: PairState ty :: Rows ty :: context) (Rows ty)))
              (ys := (.var .head)) rsT rsT]
            simp only [phrase_eval, Var.get, direction, Phrase.eval_rename, JDen.comap,
              Syntax.Binding.Renaming.eval_skip, Syntax.Binding.Renaming.eval_weaken, decRows_encRows]
            exact Prod.ext rfl (by simp [encRuns, ListLaw.denoteDecode_encode])
  rw [hfold]
  unfold mergePairs
  simp only [phrase_eval, Var.get]
  dsimp only [decRuns]
  generalize (List.map decRows (ListLaw.denoteDecode base (Rows ty) (runs.eval base runsP input))).foldr
    (mergePairsStep order.rel (asc.eval base ascP input)) (.inl (), []) = f
  rcases f with ⟨pend, out⟩
  cases pend with
  | inl u => cases u; simp only [phrase_eval]
  | inr p =>
      simp only [phrase_eval, Var.get, ListLaw.eval_consValue]
      rw [revRowsCode_eval total (xs := (.var .head : Val (Rows ty :: PairState ty :: context) (Rows ty))) rsT]
      simp only [phrase_eval, Var.get, decRows_encRows, encRuns, ListLaw.denoteDecode_encode]
      rfl

def passStepCode {context : Ctx} (order : Order ty) (st : Val context (PassState ty)) :
    Val context (PassState ty) :=
  ch% let state := st
      match listView state.runs with
      | none => state
      | some first =>
          match listView first.2 with
          | none => state
          | some _ =>
              (if state.ascending then false else true, mergePairsCode order state.ascending state.runs)

theorem passStepCode_pure {context : Ctx} (order : Order ty) (total : ty.total = true)
    {st : Val context (PassState ty)} (stP : Syntax.Core.Pure st) : Syntax.Core.Pure (passStepCode order st) := by
  have rsT := rowsTotal total
  have runsT := runsTotal total
  have psT := passStateTotal total
  have prT := total_product rsT runsT
  have mpP := mergePairsCode_pure order total
    (asc := (.projectFirst (.var (.tail (.tail .head))) :
      Val (.product (Rows ty) (Runs ty) :: .product (Rows ty) (Runs ty) :: PassState ty :: context) .bool))
    (runs := (.projectSecond (.var (.tail (.tail .head)))))
    (by simp [Syntax.Core.Pure, Phrase.admitted, total_bool, runsT, psT])
    (by simp [Syntax.Core.Pure, Phrase.admitted, total_bool, runsT, psT])
  simp only [Syntax.Core.Pure] at stP mpP ⊢
  simp [passStepCode, Phrase.admitted, total_bool, rsT, runsT, psT, prT, stP, mpP, viewValue_admitted]

theorem passStepCode_eval {context : Ctx} (order : Order ty) (total : ty.total = true)
    {st : Val context (PassState ty)} (stP : Syntax.Core.Pure st) (input : Env base context) :
    (passStepCode order st).eval base (passStepCode_pure order total stP) input =
      let cur := st.eval base stP input
      let next := passStep order.rel (cur.1, decRuns cur.2)
      (next.1, encRuns next.2) := by
  generalize passStepCode_pure order total stP = hP
  unfold passStepCode at hP ⊢
  simp only [phrase_eval, Ty.share]
  rw [ListLaw.eval_viewValue]
  simp only [phrase_eval, Var.get]
  generalize st.eval base stP input = cur
  have hdec : decRuns cur.2 = (ListLaw.denoteDecode base (Rows ty) cur.2).map decRows := rfl
  cases h1 : ListLaw.denoteDecode base (Rows ty) cur.2 with
  | nil =>
      have hd : decRuns cur.2 = [] := by rw [hdec, h1]; rfl
      rw [hd]
      simp only [passStep, phrase_eval]
      exact Prod.ext rfl (by rw [← hd, encRuns_decRuns])
  | cons r1 rest =>
      simp only []
      rw [ListLaw.eval_viewValue]
      simp only [phrase_eval, Var.get, ListLaw.denoteDecode_encode]
      cases rest with
      | nil =>
          have hd : decRuns cur.2 = [decRows r1] := by rw [hdec, h1]; rfl
          rw [hd]
          simp only [passStep, phrase_eval]
          exact Prod.ext rfl (by rw [← hd, encRuns_decRuns])
      | cons r2 rest2 =>
          have hd : decRuns cur.2 = decRows r1 :: decRows r2 :: rest2.map decRows := by
            rw [hdec, h1]; rfl
          rw [hd]
          simp only [passStep, phrase_eval, LiteralForm.denote]
          rw [mergePairsCode_eval order total
            (by simp [Syntax.Core.Pure, Phrase.admitted, total_bool, runsTotal total, passStateTotal total])
            (by simp [Syntax.Core.Pure, Phrase.admitted, total_bool, runsTotal total, passStateTotal total])]
          simp only [phrase_eval, Var.get, hd]
          exact Prod.ext (by cases cur.1 <;> rfl) rfl

def sortCompactCode {context : Ctx} (order : Order ty) (rows : Val context (Rows ty)) :
    Val context (Rows ty) :=
  let step : (context, Runs ty) ⊢ Rows ty → PassState ty → PassState ty :=
    ch% fun _ state => passStepCode order state
  ch% let runs := initRunsCode order rows
      match listView (foldr step ((true, runs) : PassState ty) runs).runs with
      | none => []
      | some first => first.1

theorem sortCompactCode_pure {context : Ctx} (order : Order ty) (total : ty.total = true)
    {rows : Val context (Rows ty)} (rowsP : Syntax.Core.Pure rows) : Syntax.Core.Pure (sortCompactCode order rows) := by
  have rT := rowTotal total
  have rsT := rowsTotal total
  have runsT := runsTotal total
  have psT := passStateTotal total
  have prT := total_product rsT runsT
  have arrT := total_arrow psT psT
  have runs0P := initRunsCode_pure order total rowsP
  have bodyP := passStepCode_pure order total
    (st := (.var .head : Val (PassState ty :: Rows ty :: Runs ty :: context) (PassState ty))) psT
  have stepP : Syntax.Core.Pure (.lam (.lam (passStepCode order (.var .head))) :
      Val (Runs ty :: context) (.arrow (Rows ty) (.arrow (PassState ty) (PassState ty)))) := by
    simp only [Syntax.Core.Pure, Phrase.admitted, rsT, psT, arrT, Bool.true_and]
    exact bodyP
  have initP : Syntax.Core.Pure (.pair (.bool true) (.var .head) : Val (Runs ty :: context) (PassState ty)) := by
    simp [Syntax.Core.Pure, Phrase.admitted, runsT]
  have loopedP := List.foldValue_pure stepP initP (values := (.var .head : Val (Runs ty :: context) (Runs ty))) runsT
  have nilP := List.nilValue_pure (context := .unit :: Runs ty :: context) rT
  simp only [Syntax.Core.Pure] at runs0P loopedP nilP ⊢
  simp [sortCompactCode, Phrase.admitted, total_bool, rsT, runsT, prT, runs0P, loopedP, nilP, viewValue_admitted]

theorem sortCompactCode_eval {context : Ctx} (order : Order ty) (total : ty.total = true)
    {rows : Val context (Rows ty)} (rowsP : Syntax.Core.Pure rows) (input : Env base context) :
    (sortCompactCode order rows).eval base (sortCompactCode_pure order total rowsP) input =
      encRows (sortCompact order.rel (decRows (rows.eval base rowsP input))) := by
  have rsT := rowsTotal total
  have runsT := runsTotal total
  have psT := passStateTotal total
  have arrT := total_arrow psT psT
  have stepBodyP := passStepCode_pure order total
    (st := (.var .head : Val (PassState ty :: Rows ty :: Runs ty :: context) (PassState ty))) psT
  have stepP : Syntax.Core.Pure (.lam (.lam (passStepCode order (.var .head))) :
      Val (Runs ty :: context) (.arrow (Rows ty) (.arrow (PassState ty) (PassState ty)))) := by
    simp only [Syntax.Core.Pure, Phrase.admitted, rsT, psT, arrT, Bool.true_and]
    exact stepBodyP
  have initP : Syntax.Core.Pure (.pair (.bool true) (.var .head) : Val (Runs ty :: context) (PassState ty)) := by
    simp [Syntax.Core.Pure, Phrase.admitted, runsT]
  have runsVarP : Syntax.Core.Pure (.var .head : Val (Runs ty :: context) (Runs ty)) := runsT
  generalize sortCompactCode_pure order total rowsP = hP
  unfold sortCompactCode at hP ⊢
  simp only [phrase_eval, Ty.share]
  rw [initRunsCode_eval order total rowsP input]
  rw [ListLaw.eval_viewValue]
  simp only [phrase_eval]
  rw [ListLaw.eval_foldValue (stepPure := stepP) (initialPure := initP) (valuesPure := runsVarP)]
  simp only [phrase_eval, Ty.share, Var.get, LiteralForm.denote]
  unfold sortCompact
  generalize initRuns order.rel (decRows (rows.eval base rowsP input)) = runs0
  have hfold : ∀ (l : List ((Rows ty).denote base)) (s : (PassState ty).denote base),
      (l.foldr (fun run acc =>
        (passStepCode order (.var .head) :
          Val (PassState ty :: Rows ty :: Runs ty :: context) (PassState ty)).eval base stepBodyP
            (acc, run, encRuns runs0, input)) s) =
      let r := runSteps (passStep order.rel) l.length (s.1, decRuns s.2)
      (r.1, encRuns r.2) := by
    intro l
    induction l with
    | nil =>
        intro s
        simp only [List.foldr_nil, List.length_nil, runSteps]
        exact Prod.ext rfl (encRuns_decRuns _).symm
    | cons _ rest ih =>
        intro s
        rw [List.foldr_cons, ih, passStepCode_eval order total
          (st := (.var .head : Val (PassState ty :: Rows ty :: Runs ty :: context) (PassState ty))) psT]
        simp only [phrase_eval, Var.get, decRuns_encRuns, List.length_cons, runSteps]
  rw [hfold]
  have hlen : (ListLaw.denoteDecode base (Rows ty) (encRuns runs0)).length = runs0.length := by
    simp [encRuns, ListLaw.denoteDecode_encode]
  rw [hlen, decRuns_encRuns]
  simp only [encRuns, ListLaw.denoteDecode_encode]
  cases hf : (runSteps (passStep order.rel) runs0.length (true, runs0)).2 with
  | nil =>
      simp only [List.map_nil, phrase_eval, ListLaw.eval_nilValue]
      rfl
  | cons r rest =>
      simp only [List.map_cons, phrase_eval]

/-- The merge-sort compaction as a closed function, shared by `Share.marked`. -/
def sortCompactFunction (order : Order ty) :
    Val [] (.arrow (Rows ty) (Rows ty)) := ch% fun rows => sortCompactCode order rows

theorem sortCompactFunction_pure (order : Order ty) (total : ty.total = true) :
    Syntax.Core.Pure (sortCompactFunction order) := by
  have rsT := rowsTotal total
  have body := sortCompactCode_pure order total
    (rows := (.var .head : Val [Rows ty] (Rows ty))) rsT
  simp only [Syntax.Core.Pure] at body ⊢
  simpa only [sortCompactFunction, Phrase.admitted, rsT, Bool.true_and, Bool.and_true] using body

def sortCompactApplied {context : Ctx} (order : Order ty) (rows : Val context (Rows ty)) :
    Val context (Rows ty) :=
  let sort : context ⊢ Rows ty → Rows ty :=
    Syntax.Binding.Share.marked (Syntax.Binding.Share.Closed.phrase ⟨_, sortCompactFunction order⟩)
  ch% sort rows

theorem sortCompactApplied_pure {context : Ctx} (order : Order ty) (total : ty.total = true)
    {rows : Val context (Rows ty)} (pure : Syntax.Core.Pure rows) : Syntax.Core.Pure (sortCompactApplied order rows) := by
  have rsT := rowsTotal total
  have arrT := total_arrow rsT rsT
  have held : Syntax.Core.Pure (Syntax.Binding.Share.Closed.phrase (context := context)
      ⟨_, sortCompactFunction order⟩) :=
    (Phrase.admitted_rename _ _).trans (sortCompactFunction_pure order total)
  simp only [Syntax.Core.Pure] at pure held ⊢
  simp [sortCompactApplied, Syntax.Binding.Share.marked, Phrase.admitted, arrT, pure, held]

theorem sortCompactApplied_eval {context : Ctx} (order : Order ty) (total : ty.total = true)
    {rows : Val context (Rows ty)} (pure : Syntax.Core.Pure rows) (input : Env base context) :
    (sortCompactApplied order rows).eval base (sortCompactApplied_pure order total pure) input =
      ListLaw.denoteEncode base (.product ty (.real .nonneg))
        (sortCompact order.rel
          (ListLaw.denoteDecode base (.product ty (.real .nonneg)) (rows.eval base pure input))) := by
  have held : Syntax.Core.Pure (Syntax.Binding.Share.Closed.phrase (context := context)
      ⟨_, sortCompactFunction order⟩) :=
    (Phrase.admitted_rename _ _).trans (sortCompactFunction_pure order total)
  have read : (Syntax.Binding.Share.Closed.phrase (context := context)
        ⟨_, sortCompactFunction order⟩).eval base held input =
      (sortCompactFunction order).eval base (sortCompactFunction_pure order total)
        (Syntax.Binding.Renaming.eval base (fun boundVar => nomatch boundVar) input) :=
    congrFun (Phrase.eval_rename base _ _ held) input
  unfold sortCompactApplied
  simp only [Syntax.Binding.Share.marked, phrase_eval, Var.get]
  refine (congrFun read (rows.eval base pure input)).trans ?_
  simp only [sortCompactFunction, phrase_eval]
  exact (sortCompactCode_eval order total
      (rows := (.var .head : Val [Rows ty] (Rows ty))) (rowsTotal total)
      (rows.eval base pure input,
        Syntax.Binding.Renaming.eval base (fun boundVar => nomatch boundVar) input)).trans
    (by simp only [phrase_eval, Var.get]; rfl)

end CodeGen

end RePPL.Inference.Exact.Enumerate.Compact.Sort
