module
public import RePPL.Ch.Syntax.Type.Glyph

public import RePPL.Inference.Marginal.Distributions.GaussianVector.Fit
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Newest
public import RePPL.Inference.Marginal.Frame.Call
public import RePPL.Ch.Surface.Derived.TabulateM
public import RePPL.Ch.Syntax.Shape
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Syntax.EvalSimp
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # First-class vector `ℝ^[d]` linear-Gaussian family and transition chain

Fixed-dimension vectors `ℝ^[d]` backed by `GaussianVector` networks of `d` nodes,
with constant `O(1)` AST size independent of `d` via `positions [d]` and `tabulate`.

* `vecToList` and `listToVec` convert between `ℝ^[d]` and `List ℝ` along
  `Shape.enumerate [d]`.
* `vecGaussian` and `vecNormal` draw a `d`-dimensional Gaussian vector.
* `vecGaussianObs` scores a linear-Gaussian observation `y ~ N(b + ⟨h, x⟩, v)`
  against a vector `x : ℝ^[d]`.
* `vecGaussianStep` applies a `d`-dimensional linear-Gaussian transition block
  to `x : ℝ^[d]`, and `vecStepChain` flips the joint law `(x, x')` by
  composing `growDraw` with `newestRows` (`vecStepChain_flips`).
* `vecCell` absorbs `vecGaussianObs` exactly (`vecCell_absorbs`).
-/

namespace RePPL.Inference.Marginal.Distributions.GaussianVector

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Call (call₁)
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.Frame.Extend.Reading (parentFirst childFirst parentFirst_apply
  childFirst_apply flips_of_reading)
open RePPL.Distributions.GaussianVector.Update (ObservationTy toNetwork length_toNetwork)
open RePPL.Distributions.GaussianVector.Network (RowTy networkDraw drawStep)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier rowCarrier toRow toRows
  realList_measurable reals_measurable readReals readReals_measurable)
open RePPL.Distributions.Functions.List (reals realList realList_reals reals_realList appendFn
  appendFn_eval dropAlongFn dropAlongFn_eval)
open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode
  denoteEncode_decode eval_nilValue eval_consValue eval_viewValue eval_foldValue)
open RePPL.Ch.Surface.Derived.TabulateM (lanes)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_embed toAtomic_measurable
  ofAtomicEnvironmentHom ofAtomicEnvironment_measurable)
open RePPL.Ch.Meaning.Retry.WithinKernel (lawMeasure_unit)
open RePPL.Ch.Meaning.Retry.Kernel (lawMeasure_bind_reading)
open Probability.Analysis.Gaussian (blockWord permute permute_blockWord permute_measurable
  take_measurable drop_measurable)

abbrev Vec (d : Nat) : Ty := .tensor [d] (.real .all)

abbrev VecPos (d : Nat) : Ty := .tensor [d] (.real .positive)

abbrev VecMat (d : Nat) : Ty := .tensor [d] (Vec d)

abbrev VecRow (d : Nat) : Ty := ty% {offset : ℝ, coefficients : Vec d, variance : ℝ>0}

abbrev VecObs (d : Nat) : Ty := ty% {row : VecRow d, value : ℝ}

abbrev vecCarrier (d : Nat) : Syntax.FirstOrder (Vec d) := .tensor [d] (.real .all)

abbrev vecRowCarrier (d : Nat) : Syntax.FirstOrder (VecRow d) :=
  .product (.real .all) (.product (vecCarrier d) (.real .positive))

abbrev vecObsCarrier (d : Nat) : Syntax.FirstOrder (VecObs d) :=
  .product (vecRowCarrier d) (.real .all)

theorem pure_call₁ {target : Ctx} {A B : Ty} (phrase : Val [A] B) (a : Val target A)
    (pPhrase : Pure phrase) (pa : Pure a) : Pure (phrase.subst (call₁ a)) :=
  Phrase.admitted_subst phrase (fun {_} v _ => match v with | .head => pa) pPhrase

theorem pure_two {target : Ctx} {A₁ A₂ B : Ty} (phrase : Val [A₂, A₁] B)
    (a₂ : Val target A₂) (a₁ : Val target A₁)
    (pPhrase : Pure phrase) (p₂ : Pure a₂) (p₁ : Pure a₁) :
    Pure (phrase.subst (two a₂ a₁)) :=
  Phrase.admitted_subst phrase (fun {_} v _ => match v with
    | .head => p₂
    | .tail .head => p₁) pPhrase

theorem eval_call₁ {target : Ctx} {A B : Ty} (phrase : Val [A] B) (a : Val target A)
    (pPhrase : Pure phrase) (pa : Pure a) (pSub : Pure (phrase.subst (call₁ a)))
    (env : Env base target) :
    (phrase.subst (call₁ a)).eval base pSub env =
      phrase.eval base pPhrase (a.eval base pa env, ()) :=
  Phrase.eval_subst base phrase (call₁ a) (a.eval base pa env, ()) env
    (fun | .head, _ => rfl) pPhrase pSub

theorem eval_two {target : Ctx} {A₁ A₂ B : Ty} (phrase : Val [A₂, A₁] B)
    (a₂ : Val target A₂) (a₁ : Val target A₁)
    (pPhrase : Pure phrase) (p₂ : Pure a₂) (p₁ : Pure a₁)
    (pSub : Pure (phrase.subst (two a₂ a₁))) (env : Env base target) :
    (phrase.subst (two a₂ a₁)).eval base pSub env =
      phrase.eval base pPhrase (a₂.eval base p₂ env, a₁.eval base p₁ env, ()) :=
  Phrase.eval_subst base phrase (two a₂ a₁)
    (a₂.eval base p₂ env, a₁.eval base p₁ env, ()) env
    (fun | .head, _ => rfl | .tail .head, _ => rfl) pPhrase pSub

theorem fitTo_pure : Pure fitTo := rfl

section Conversions

variable {c : Ctx}

def vecLanes (d : Nat) : Val c (.list (.index [d])) :=
  lanes [d]

theorem vecLanes_pure (d : Nat) : Pure (vecLanes (c := c) d) := rfl

theorem vecLanes_decode (d : Nat) (env : Env base c) :
    denoteDecode base (.index [d]) ((vecLanes d).eval base (vecLanes_pure d) env) =
      Shape.enumerate [d] := by
  simp only [vecLanes, lanes, phrase_eval]
  exact denoteDecode_encode base (.index [d]) (Shape.enumerate [d])

def rulerVec (d : Nat) : Val c Nodes := ch% foldr (fun _ rest => (0 : ℝ) :: rest) [] (vecLanes d)

theorem rulerVec_pure (d : Nat) : Pure (rulerVec (c := c) d) :=
  Surface.Derived.List.foldValue_pure rfl rfl rfl

theorem rulerVec_length (d : Nat) (env : Env base c) (pure : Pure (rulerVec (c := c) d)) :
    (denoteDecode base (.real .all) ((rulerVec d).eval base pure env)).length = d := by
  revert pure
  unfold rulerVec
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp pure
  rw [eval_foldValue base parts.1 parts.2.1 parts.2.2, vecLanes_decode]
  simp only [phrase_eval, Var.get, Ty.share, eval_consValue, eval_nilValue]
  have walk : ∀ (z : (Ty.real .all).denote base) (ps : List (Shape.Index [d])),
      (denoteDecode base (.real .all)
        (ps.foldr (fun _ acc => denoteEncode base (.real .all)
            (z :: denoteDecode base (.real .all) acc))
          (denoteEncode base (.real .all) []))).length = ps.length := by
    intro z ps
    induction ps with
    | nil => simp only [List.foldr_nil, denoteDecode_encode, List.length_nil]
    | cons _ rest ih =>
        rw [List.foldr_cons, denoteDecode_encode, List.length_cons, ih]
        rfl
  exact (walk _ (Shape.enumerate [d])).trans (by rw [Shape.length_enumerate]; exact Nat.mul_one d)

def vecToList {d : Nat} : Val [Vec d] Nodes :=
  ch% vector ⊢ foldr (fun i rest => vector[i] :: rest) [] (vecLanes d)

def listToVec {d : Nat} : Val [Nodes] (Vec d) :=
  ch% values ⊢
    ⟨i ↦ (foldr
      (fun j read rest =>
        match listView rest with
        | inl _ => 0
        | inr cell => if j == i then cell.1 else read cell.2)
      (fun _ => 0)
      (vecLanes d) : List ℝ → ℝ) values⟩

theorem vecToList_pure (d : Nat) : Pure (vecToList (d := d)) :=
  Surface.Derived.List.foldValue_pure rfl rfl rfl

theorem listToVec_pure (d : Nat) : Pure (listToVec (d := d)) := by
  simp only [listToVec, Syntax.Core.Pure, Phrase.admitted, Bool.and_eq_true]
  exact ⟨Surface.Derived.List.foldValue_pure rfl rfl rfl, rfl⟩

theorem vecToList_safe (d : Nat) : Safe (vecToList (d := d)) Measure.Set.univ :=
  Safe.of_pure (vecToList_pure d) _

theorem listToVec_safe (d : Nat) : Safe (listToVec (d := d)) Measure.Set.univ :=
  Safe.of_pure (listToVec_pure d) _

theorem vecToList_decode (d : Nat) (v : (Vec d).denote base) :
    denoteDecode base (.real .all) ((vecToList (d := d)).eval base (vecToList_pure d) (v, ())) =
      (Shape.enumerate [d]).map v := by
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (vecToList_pure d)
  unfold vecToList
  rw [eval_foldValue base parts.1 parts.2.1 parts.2.2, vecLanes_decode]
  simp only [phrase_eval, Var.get, Ty.share, eval_consValue, eval_nilValue]
  have walk : ∀ ps : List (Shape.Index [d]),
      denoteDecode base (.real .all)
        (ps.foldr (fun pos acc => denoteEncode base (.real .all)
            (v pos :: denoteDecode base (.real .all) acc))
          (denoteEncode base (.real .all) [])) = ps.map v := by
    intro ps
    induction ps with
    | nil => simp only [List.foldr_nil, denoteDecode_encode, List.map_nil]
    | cons pos rest ih =>
        rw [List.foldr_cons, denoteDecode_encode, ih, List.map_cons]
  exact walk (Shape.enumerate [d])

def readAt {α : Type} {d : Nat} (default : α) (target : Shape.Index [d]) :
    List (Shape.Index [d]) → List α → α
  | [], _ => default
  | _, [] => default
  | pos :: rest, head :: tail =>
      match Shape.indexEqual [d] pos target with
      | true => head
      | false => readAt default target rest tail

private theorem readAt_map {α : Type} {d : Nat} (default : α) (v : Shape.Index [d] → α) :
    ∀ (ps : List (Shape.Index [d])) (target : Shape.Index [d]),
      ps.Nodup → target ∈ ps → readAt default target ps (ps.map v) = v target
  | [], _, _, h => nomatch h
  | pos :: rest, target, hnodup, hmem => by
      simp only [List.map_cons, readAt]
      by_cases h : pos = target
      · subst h
        rw [Shape.indexEqual_iff.mpr rfl]
      · have hf : Shape.indexEqual [d] pos target = false := by
          cases he : Shape.indexEqual [d] pos target
          · rfl
          · exact absurd (Shape.indexEqual_iff.mp he) h
        rw [hf]
        have hmem' : target ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact absurd rfl h
          · exact h'
        exact readAt_map default v rest target (List.nodup_cons.mp hnodup).2 hmem'

private theorem map_readAt {α : Type} {d : Nat} (default : α) :
    ∀ (ps : List (Shape.Index [d])) (xs : List α),
      ps.Nodup → xs.length = ps.length → ps.map (fun target => readAt default target ps xs) = xs
  | [], [], _, _ => rfl
  | pos :: rest, x :: xs, hnodup, hlen => by
      rw [List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.map_cons]
      congr 1
      · simp only [readAt, Shape.indexEqual_iff.mpr rfl]
      · refine (List.map_congr_left fun q hq => ?_).trans (map_readAt default rest xs hnodup.2 hlen)
        have hne : pos ≠ q := fun he => hnodup.1 (he ▸ hq)
        have hf : Shape.indexEqual [d] pos q = false := by
          cases he : Shape.indexEqual [d] pos q
          · rfl
          · exact absurd (Shape.indexEqual_iff.mp he) hne
        simp only [readAt, hf]

theorem listToVec_eval (d : Nat) (xs : Nodes.denote base) (target : Shape.Index [d]) :
    (listToVec (d := d)).eval base (listToVec_pure d) (xs, ()) target =
      readAt (LiteralForm.denote base (LiteralForm.real (place := .top) .all) ⟨0, rfl⟩) target
        (Shape.enumerate [d]) (denoteDecode base (.real .all) xs) := by
  have pAll : Pure (listToVec (d := d)) := listToVec_pure d
  unfold listToVec at pAll ⊢
  simp only [phrase_eval]
  have pFold : Pure (Surface.Derived.List.foldValue
      (.lam (.lam (.lam
        (.valueSumCases (Surface.Derived.List.viewValue (.var .head))
          (.literal (.real .all) ⟨0, rfl⟩)
          (.ite (.indexEq (.var (.tail (.tail (.tail .head)))) (.var (.tail (.tail (.tail (.tail .head))))))
            (.projectFirst (.var .head))
            (.app (.var (.tail (.tail .head))) (.projectSecond (.var .head))))))))
      (.lam (.literal (.real .all) ⟨0, rfl⟩))
      (vecLanes (c := [.index [d], Nodes]) d)) :=
    Surface.Derived.List.foldValue_pure rfl rfl rfl
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp pFold
  rw [eval_foldValue base parts.1 parts.2.1 parts.2.2, vecLanes_decode]
  simp only [phrase_eval, Var.get, Ty.share, eval_viewValue]
  generalize Shape.enumerate [d] = ps
  induction ps generalizing xs with
  | nil => rfl
  | cons pos rest ih =>
      rw [List.foldr_cons]
      cases hrem : denoteDecode base (.real .all) xs with
      | nil => rfl
      | cons head tail =>
          simp only [readAt]
          cases Shape.indexEqual [d] pos target with
          | true => rfl
          | false =>
              rw [ih (denoteEncode base (.real .all) tail), denoteDecode_encode]

theorem listToVec_vecToList (d : Nat) (v : (Vec d).denote base) :
    (listToVec (d := d)).eval base (listToVec_pure d)
        ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()), ()) = v := by
  funext target
  rw [listToVec_eval, vecToList_decode]
  exact readAt_map _ v (Shape.enumerate [d]) target
    (RePPL.Ch.Syntax.Shape.enumerate_nodup [d]) (Shape.mem_enumerate [d] target)

theorem vecToList_listToVec (d : Nat) (xs : Nodes.denote base)
    (sized : (denoteDecode base (.real .all) xs).length = d) :
    (vecToList (d := d)).eval base (vecToList_pure d)
        ((listToVec (d := d)).eval base (listToVec_pure d) (xs, ()), ()) = xs := by
  have decoded :
      denoteDecode base (.real .all)
        ((vecToList (d := d)).eval base (vecToList_pure d)
          ((listToVec (d := d)).eval base (listToVec_pure d) (xs, ()), ())) =
        denoteDecode base (.real .all) xs := by
    rw [vecToList_decode]
    have mapped : (Shape.enumerate [d]).map ((listToVec (d := d)).eval base (listToVec_pure d) (xs, ())) =
        (Shape.enumerate [d]).map
          (fun target => readAt (LiteralForm.denote base (LiteralForm.real (place := .top) .all) ⟨0, rfl⟩)
            target (Shape.enumerate [d]) (denoteDecode base (.real .all) xs)) :=
      List.map_congr_left fun target _ => listToVec_eval d xs target
    rw [mapped]
    have hEnumLen : (Shape.enumerate [d]).length = d := by
      rw [Shape.length_enumerate]
      exact Nat.mul_one d
    exact map_readAt _ (Shape.enumerate [d]) (denoteDecode base (.real .all) xs)
      (RePPL.Ch.Syntax.Shape.enumerate_nodup [d]) (sized.trans hEnumLen.symm)
  have encoded := congrArg (denoteEncode base (.real .all)) decoded
  rwa [denoteEncode_decode, denoteEncode_decode] at encoded

end Conversions

section FitEquiv

theorem fitTo_eval_eq_of_length (b₁ b₂ : Nodes.denote base) (rows : Rows.denote base)
    (sameLen : (denoteDecode base (.real .all) b₁).length = (denoteDecode base (.real .all) b₂).length) :
    fitTo.eval base fitTo_pure (rows, b₁, ()) = fitTo.eval base fitTo_pure (rows, b₂, ()) := by
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.left fitTo_pure)
  unfold fitTo
  simp only [phrase_eval]
  rw [eval_foldValue base parts.1 parts.2.1 parts.2.2,
    eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, eval_consValue, eval_nilValue, eval_viewValue]
  have walk : ∀ {α β : Type} (step : α → β → β) (init : β),
      (∀ x y acc, step x acc = step y acc) →
      ∀ (l₁ l₂ : List α), l₁.length = l₂.length → l₁.foldr step init = l₂.foldr step init := by
    intro α β step init hIndep l₁
    induction l₁ with
    | nil =>
        intro l₂ h
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp at h
    | cons x t₁ ih =>
        intro l₂ h
        cases l₂ with
        | nil => simp at h
        | cons y t₂ =>
            simp only [List.length_cons, Nat.succ.injEq] at h
            rw [List.foldr_cons, List.foldr_cons, ih t₂ h, hIndep x y]
  exact congrFun (walk _ _ (fun _ _ _ => rfl) _ _ sameLen) rows

def vecFit (d : Nat) : Val [Rows] Rows := ch% rows ⊢ fitTo (rulerVec d) rows

theorem vecFit_pure (d : Nat) : Pure (vecFit d) :=
  pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)

theorem vecFit_safe (d : Nat) : Safe (vecFit d) Measure.Set.univ :=
  Safe.of_pure (vecFit_pure d) _

theorem fitTo_two_eq_fitted {c : Ctx} (d : Nat) (rowsVal : Val c Rows)
    (rowsPure : Pure rowsVal) (env : Env base c) :
    (fitTo.subst (two rowsVal (rulerVec d))).eval base
        (pure_two fitTo rowsVal (rulerVec d) fitTo_pure rowsPure (rulerVec_pure d)) env =
      (fitted d).eval base (fitted_pure d) (rowsVal.eval base rowsPure env, ()) := by
  have h1 := eval_two fitTo rowsVal (rulerVec d) fitTo_pure rowsPure (rulerVec_pure d)
    (pure_two fitTo rowsVal (rulerVec d) fitTo_pure rowsPure (rulerVec_pure d)) env
  have h2 := Phrase.eval_subst base fitTo (fitGiven d (.var .head))
    (rowsVal.eval base rowsPure env,
      (ruler (c := [Rows]) d).eval base (ruler_pure d) ((rowsVal.eval base rowsPure env, ()) : Env base [Rows]), ())
    ((rowsVal.eval base rowsPure env, ()) : Env base [Rows])
    (fun
      | .head, _ => by
          change (Val.var .head : Val [Rows] Rows).eval base rfl (rowsVal.eval base rowsPure env, ()) = _
          simp only [phrase_eval, Var.get]
      | .tail .head, _ => rfl) fitTo_pure (fitted_pure d)
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hLen : (denoteDecode base (.real .all)
        ((rulerVec (c := c) d).eval base (rulerVec_pure d) env)).length =
      (denoteDecode base (.real .all)
        ((ruler (c := [Rows]) d).eval base (ruler_pure d) ((rowsVal.eval base rowsPure env, ()) : Env base [Rows]))).length :=
    (rulerVec_length d env (rulerVec_pure d)).trans
      (ruler_length (c := [Rows]) ((rowsVal.eval base rowsPure env, ()) : Env base [Rows]) d (ruler_pure d)).symm
  exact fitTo_eval_eq_of_length _ _ (rowsVal.eval base rowsPure env) hLen

theorem vecFit_eval_eq_fitted (d : Nat) (rows : Rows.denote base) :
    (vecFit d).eval base (vecFit_pure d) (rows, ()) =
      (fitted d).eval base (fitted_pure d) (rows, ()) := by
  have h := fitTo_two_eq_fitted (c := [Rows]) d (.var .head) rfl (rows, ())
  simp only [phrase_eval, Var.get] at h
  exact h

theorem vecFit_meaning (d : Nat) (statistic : (space Rows).Carrier) :
    Safe.Meaning.meaning (vecFit d) (vecFit_safe d) (statistic, ()) = fitAt d statistic := by
  have eqAtom : Space.Comparison.toAtomic rowsCarrier
        (Safe.Meaning.meaning (vecFit d) (vecFit_safe d) (statistic, ())) =
      Space.Comparison.toAtomic rowsCarrier (fitAt d statistic) := by
    rw [fitAt_atomic]
    refine (Safe.FirstOrder.toAtomic_meaning
      (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro)
      rowsCarrier (vecFit d) (vecFit_pure d) (vecFit_safe d) (statistic, ())).trans ?_
    exact vecFit_eval_eq_fitted d _
  have back := congrArg (Space.Comparison.ofAtomic rowsCarrier) eqAtom
  rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back

end FitEquiv

section Programs

/-- Independent diagonal Gaussian rows from a mean vector and positive variance vector. -/
def vecPriorRows {d : Nat} : Val [VecPos d, Vec d] Rows :=
  ch% means, variances ⊢
    foldr (fun i rest => (means[i], ([], variances[i])) :: rest) [] (vecLanes d)

/-- Linear-Gaussian transition rows `x' ~ N(F x + offset, diag(variance))` over `ℝ^[d]`. -/
def vecTransRows {d : Nat} : Val [VecPos d, Vec d, VecMat d] Rows :=
  ch% matrix, offsets, variances ⊢
    foldr (fun i rest => (offsets[i], (vecToList matrix[i], variances[i])) :: rest) [] (vecLanes d)

theorem vecPriorRows_pure (d : Nat) : Pure (vecPriorRows (d := d)) :=
  Surface.Derived.List.foldValue_pure rfl rfl rfl

theorem vecTransRows_pure (d : Nat) : Pure (vecTransRows (d := d)) :=
  Surface.Derived.List.foldValue_pure
    (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl,
      (Surface.Derived.List.consValue_pure_iff _ _).mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
          Bool.and_eq_true_iff.mpr ⟨pure_call₁ (vecToList (d := d)) _ (vecToList_pure d) rfl, rfl⟩⟩,
        rfl⟩⟩⟩)
    rfl rfl

theorem vecPriorRows_safe (d : Nat) : Safe (vecPriorRows (d := d)) Measure.Set.univ :=
  Safe.of_pure (vecPriorRows_pure d) _

theorem vecTransRows_safe (d : Nat) : Safe (vecTransRows (d := d)) Measure.Set.univ :=
  Safe.of_pure (vecTransRows_pure d) _

/-- Convert a vector observation `((b, (h, v)), y)` into a list-row observation. -/
def obsRowVal {c : Ctx} (d : Nat) (obs : Val c (VecObs d)) : Val c ObservationTy :=
  ch% ((obs.row.offset, (vecToList obs.row.coefficients, obs.row.variance)), obs.value)

theorem obsRowVal_pure {c : Ctx} (d : Nat) {obs : Val c (VecObs d)} (obsPure : Pure obs) :
    Pure (obsRowVal d obs) :=
  Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr
      ⟨obsPure,
        Bool.and_eq_true_iff.mpr
          ⟨pure_call₁ (vecToList (d := d)) _ (vecToList_pure d) obsPure, obsPure⟩⟩,
      obsPure⟩

def vecGaussianFirst (d : Nat) : Code [Rows] .prob Nodes := ch% nodesDraw (vecFit d)

def vecGaussianSecond (d : Nat) : Val [Nodes, Rows] (Vec d) := ch% rows, nodes ⊢ listToVec nodes

/-- Draw a `d`-dimensional Gaussian vector from a network statistic `rows`. -/
def vecGaussian {d : Nat} : Code [Rows] .prob (Vec d) :=
  ch% do
    let nodes ← vecGaussianFirst d
    return listToVec nodes

/-- Draw a `d`-dimensional diagonal Gaussian vector `N(mean, diag(variance))`. -/
def vecNormal {d : Nat} : Code [VecPos d, Vec d] .prob (Vec d) := ch% vecGaussian vecPriorRows

/-- Linear-Gaussian observation density `y ~ N(b + ⟨h, x⟩, v)` against a vector `x : ℝ^[d]`. -/
def vecGaussianObs {d : Nat} : Val [Vec d, VecObs d] (.real .nonneg) :=
  ch% obs, x ⊢ rowLikelihood (obsRowVal d obs) (vecToList x)

/-- Marginal evidence weight for absorbing a vector linear-Gaussian observation into `rows`. -/
def vecRowsWeight {d : Nat} : Val [Rows, VecObs d] (.real .nonneg) :=
  ch% obs, rows ⊢ rowsWeight (obsRowVal d obs) (fitTo (rulerVec d) rows)

/-- Posterior network statistic after absorbing a vector linear-Gaussian observation into `rows`. -/
def vecRowsMove {d : Nat} : Val [Rows, VecObs d] Rows :=
  ch% obs, rows ⊢ rowsMove (obsRowVal d obs) (fitTo (rulerVec d) rows)

def vecStepSub (d : Nat) : Substitution [Nodes, Rows] [Vec d, Rows] :=
  two (Δ := [Vec d, Rows])
    (ch% block, x ⊢ vecToList x) (ch% block, x ⊢ fitTo (rulerVec d) block)

def vecStepFirst (d : Nat) : Code [Vec d, Rows] .prob Nodes :=
  ch% block, x ⊢ growDraw (fitTo (rulerVec d) block) (vecToList x)

def newestVector {c : Ctx} (d : Nat) (nodes : Val c Nodes) : Val c (Vec d) :=
  ch% listToVec (dropAlongFn (rulerVec d) nodes)

def vecStepSecond (d : Nat) : Val [Nodes, Vec d, Rows] (Vec d) :=
  ch% block, x, nodes ⊢ newestVector d nodes

/-- Linear-Gaussian vector transition step `x' | x` driven by a `d`-row network block. -/
def vecGaussianStep {d : Nat} : Code [Vec d, Rows] .prob (Vec d) :=
  ch% do
    let nodes ← vecStepFirst d
    return newestVector d nodes

/-- Statistic extension for `vecGaussianStep`: returns `(marginalRows, reverseCondRows)`. -/
def vecStepExtend {d : Nat} : Val [Rows, Rows] (.product Rows Rows) :=
  let fittedBlock : Val [Rows, Rows] Rows := ch% block, rows ⊢ fitTo (rulerVec d) block
  let fittedRows : Val [Rows, Rows] Rows := ch% block, rows ⊢ fitTo (rulerVec d) rows
  ch% newestRows fittedBlock (appendFn fittedRows fittedBlock)

def vecCondSub (d : Nat) : Substitution [Nodes, Rows] [.product Rows (Vec d)] :=
  two (Δ := [.product Rows (Vec d)])
    (ch% state ⊢ vecToList state.2) (ch% state ⊢ state.1)

def vecCondFirst (d : Nat) : Code [.product Rows (Vec d)] .prob Nodes :=
  ch% state ⊢ growDraw state.1 (vecToList state.2)

def vecCondSecond (d : Nat) : Val [Nodes, .product Rows (Vec d)] (Vec d) :=
  ch% state, nodes ⊢ newestVector d nodes

/-- Reverse conditional draw `x | x'` paired with `vecStepExtend`. -/
def vecCondDraw {d : Nat} : Code [.product Rows (Vec d)] .prob (Vec d) :=
  ch% do
    let nodes ← vecCondFirst d
    return newestVector d nodes

theorem vecGaussianObs_pure (d : Nat) : Pure (vecGaussianObs (d := d)) :=
  pure_two rowLikelihood ((vecToList (d := d)).subst (call₁ (.var .head)))
    (obsRowVal d (.var (.tail .head))) rowLikelihood_pure
    (pure_call₁ (vecToList (d := d)) _ (vecToList_pure d) rfl) (obsRowVal_pure d rfl)

theorem vecRowsWeight_pure (d : Nat) : Pure (vecRowsWeight (d := d)) :=
  pure_two rowsWeight (fitTo.subst (two (.var .head) (rulerVec d)))
    (obsRowVal d (.var (.tail .head))) rowsWeight_pure
    (pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)) (obsRowVal_pure d rfl)

theorem vecRowsMove_pure (d : Nat) : Pure (vecRowsMove (d := d)) :=
  pure_two rowsMove (fitTo.subst (two (.var .head) (rulerVec d)))
    (obsRowVal d (.var (.tail .head))) rowsMove_pure
    (pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)) (obsRowVal_pure d rfl)

theorem vecStepExtend_pure (d : Nat) : Pure (vecStepExtend (d := d)) :=
  pure_two newestRows
    (.app (.app appendFn (fitTo.subst (two (.var .head) (rulerVec d))))
      (fitTo.subst (two (.var (.tail .head)) (rulerVec d))))
    (fitTo.subst (two (.var (.tail .head)) (rulerVec d)))
    newestRows_pure
    (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
      pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)⟩,
      pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)⟩)
    (pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d))

theorem vecGaussianObs_safe (d : Nat) : Safe (vecGaussianObs (d := d)) Measure.Set.univ :=
  Safe.of_pure (vecGaussianObs_pure d) _

theorem vecRowsWeight_safe (d : Nat) : Safe (vecRowsWeight (d := d)) Measure.Set.univ :=
  Safe.of_pure (vecRowsWeight_pure d) _

theorem vecRowsMove_safe (d : Nat) : Safe (vecRowsMove (d := d)) Measure.Set.univ :=
  Safe.of_pure (vecRowsMove_pure d) _

theorem vecStepExtend_safe (d : Nat) : Safe (vecStepExtend (d := d)) Measure.Set.univ :=
  Safe.of_pure (vecStepExtend_pure d) _

theorem vecGaussianFirst_safe (d : Nat) : Safe (vecGaussianFirst d) Measure.Set.univ :=
  Safe.subst _ _ (fun | .head => vecFit_safe d) nodesDraw_safe

theorem vecGaussianSecond_pure (d : Nat) : Pure (vecGaussianSecond d) :=
  pure_call₁ (listToVec (d := d)) (.var .head) (listToVec_pure d) rfl

theorem vecGaussianSecond_safe (d : Nat) : Safe (vecGaussianSecond d) Measure.Set.univ :=
  Safe.of_pure (vecGaussianSecond_pure d) _

theorem vecGaussian_safe (d : Nat) : Safe (vecGaussian (d := d)) Measure.Set.univ :=
  Safe.bind (vecGaussianFirst_safe d) (Safe.ret (vecGaussianSecond_safe d))

theorem vecNormal_safe (d : Nat) : Safe (vecNormal (d := d)) Measure.Set.univ :=
  Safe.subst _ _ (fun | .head => vecPriorRows_safe d) (vecGaussian_safe d)

theorem vecStepSub_safe (d : Nat) :
    ∀ {ty : Ty} (boundVar : Var [Nodes, Rows] ty), Safe (vecStepSub d boundVar) Measure.Set.univ
  | _, .head => Safe.of_pure (pure_call₁ (vecToList (d := d)) _ (vecToList_pure d) rfl) _
  | _, .tail .head => Safe.of_pure (pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)) _

theorem vecStepFirst_safe (d : Nat) : Safe (vecStepFirst d) Measure.Set.univ :=
  Safe.subst _ _ (vecStepSub_safe d) growDraw_safe

theorem vecStepSecond_pure (d : Nat) : Pure (vecStepSecond d) :=
  pure_call₁ (listToVec (d := d)) (.app (.app dropAlongFn (rulerVec d)) (.var .head))
    (listToVec_pure d) (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rulerVec_pure d⟩, rfl⟩)

theorem vecStepSecond_safe (d : Nat) : Safe (vecStepSecond d) Measure.Set.univ :=
  Safe.of_pure (vecStepSecond_pure d) _

theorem vecGaussianStep_safe (d : Nat) : Safe (vecGaussianStep (d := d)) Measure.Set.univ :=
  Safe.bind (vecStepFirst_safe d) (Safe.ret (vecStepSecond_safe d))

theorem vecCondSub_safe (d : Nat) :
    ∀ {ty : Ty} (boundVar : Var [Nodes, Rows] ty), Safe (vecCondSub d boundVar) Measure.Set.univ
  | _, .head => Safe.of_pure (pure_call₁ (vecToList (d := d)) _ (vecToList_pure d) rfl) _
  | _, .tail .head => Safe.projectFirst (Safe.var _)

theorem vecCondFirst_safe (d : Nat) : Safe (vecCondFirst d) Measure.Set.univ :=
  Safe.subst _ _ (vecCondSub_safe d) growDraw_safe

theorem vecCondSecond_pure (d : Nat) : Pure (vecCondSecond d) :=
  pure_call₁ (listToVec (d := d)) (.app (.app dropAlongFn (rulerVec d)) (.var .head))
    (listToVec_pure d) (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rulerVec_pure d⟩, rfl⟩)

theorem vecCondSecond_safe (d : Nat) : Safe (vecCondSecond d) Measure.Set.univ :=
  Safe.of_pure (vecCondSecond_pure d) _

theorem vecCondDraw_safe (d : Nat) : Safe (vecCondDraw (d := d)) Measure.Set.univ :=
  Safe.bind (vecCondFirst_safe d) (Safe.ret (vecCondSecond_safe d))

noncomputable def vecCell (d : Nat) : CellFamily Rows (Vec d) (VecObs d) where
  draw := vecGaussian (d := d)
  drawSafe := vecGaussian_safe d
  likelihood := vecGaussianObs (d := d)
  weight := vecRowsWeight (d := d)
  move := vecRowsMove (d := d)
  likelihoodSafe := vecGaussianObs_safe d
  weightSafe := vecRowsWeight_safe d
  moveSafe := vecRowsMove_safe d

noncomputable def vecStepChain (d : Nat) : Chain (vecCell d).toDrawFamily Rows (Vec d) where
  rootStat := Rows
  condStat := Rows
  root := (vecCell d).toDrawFamily
  cond := ⟨vecCondDraw (d := d), vecCondDraw_safe d⟩
  kernel := vecGaussianStep (d := d)
  extend := vecStepExtend (d := d)
  kernelSafe := vecGaussianStep_safe d
  extendSafe := vecStepExtend_safe d

end Programs

section Laws

noncomputable def listToVecRaw (d : Nat) (xs : List Measure.Real.Carrier) : (Vec d).denote base :=
  (listToVec (d := d)).eval base (listToVec_pure d) (realList xs, ())

theorem listToVec_eval_measurable (d : Nat) :
    Measure.MeasurableMap listCarrier.space (vecCarrier d).space
      (fun xs => (listToVec (d := d)).eval base (listToVec_pure d) (xs, ())) := by
  let ctxEv : Carrier.Space.FirstOrderContext [Nodes] :=
    Carrier.Space.FirstOrderContext.cons (context := []) listCarrier True.intro
  have read : (fun xs : Nodes.denote base =>
        (listToVec (d := d)).eval base (listToVec_pure d) (xs, ())) =
      fun xs => Space.Comparison.toAtomic (vecCarrier d)
        (Safe.Meaning.meaning (listToVec (d := d)) (listToVec_safe d)
          (ofAtomicEnvironmentHom ctxEv (xs, ()))) :=
    funext fun xs =>
      (Safe.FirstOrder.toAtomic_meaning_ofAtomic ctxEv (vecCarrier d)
        (listToVec (d := d)) (listToVec_pure d) (listToVec_safe d) (xs, ())).symm
  rw [read]
  have hPair : Measure.MeasurableMap listCarrier.space ctxEv.space (fun xs => (xs, ())) :=
    Measure.Space.pair_measurable (Measure.MeasurableMap.identity listCarrier.space)
      (Measure.MeasurableMap.constant listCarrier.space
        (Carrier.Space.FirstOrderContext.space (context := []) True.intro) ())
  intro set hm
  exact hPair (ofAtomicEnvironment_measurable ctxEv
    ((Safe.Meaning.meaning (listToVec (d := d)) (listToVec_safe d)).toMeasurable
      (toAtomic_measurable (vecCarrier d) hm)))

theorem listToVecRaw_measurable (d : Nat) :
    Measure.MeasurableMap Law.Nodes (vecCarrier d).space (listToVecRaw d) :=
  Measure.MeasurableMap.comp (listToVec_eval_measurable d) realList_measurable

theorem vecToList_eval_measurable (d : Nat) :
    Measure.MeasurableMap (vecCarrier d).space listCarrier.space
      (fun v => (vecToList (d := d)).eval base (vecToList_pure d) (v, ())) := by
  let ctxEv : Carrier.Space.FirstOrderContext [Vec d] :=
    Carrier.Space.FirstOrderContext.cons (context := []) (vecCarrier d) True.intro
  have read : (fun v : (Vec d).denote base =>
        (vecToList (d := d)).eval base (vecToList_pure d) (v, ())) =
      fun v => Space.Comparison.toAtomic listCarrier
        (Safe.Meaning.meaning (vecToList (d := d)) (vecToList_safe d)
          (ofAtomicEnvironmentHom ctxEv (v, ()))) :=
    funext fun v =>
      (Safe.FirstOrder.toAtomic_meaning_ofAtomic ctxEv listCarrier
        (vecToList (d := d)) (vecToList_pure d) (vecToList_safe d) (v, ())).symm
  rw [read]
  have hPair : Measure.MeasurableMap (vecCarrier d).space ctxEv.space (fun v => (v, ())) :=
    Measure.Space.pair_measurable (Measure.MeasurableMap.identity (vecCarrier d).space)
      (Measure.MeasurableMap.constant (vecCarrier d).space
        (Carrier.Space.FirstOrderContext.space (context := []) True.intro) ())
  intro set hm
  exact hPair (ofAtomicEnvironment_measurable ctxEv
    ((Safe.Meaning.meaning (vecToList (d := d)) (vecToList_safe d)).toMeasurable
      (toAtomic_measurable listCarrier hm)))

noncomputable def vecLaw (d : Nat) (statistic : (space Rows).Carrier) :
    Probability.Measure.Measure (vecCarrier d).space :=
  (Law.relate (rowsOf (fitAt d statistic))).map (listToVecRaw d) (listToVecRaw_measurable d)

theorem vecDraws_reading (d : Nat) (statistic : (space Rows).Carrier) :
    lawMeasure .sfin (vecCarrier d) ((vecCell d).drawLaw statistic) = vecLaw d statistic := by
  show lawMeasure .sfin (vecCarrier d)
    (Marginal.law (Phrase.bind (vecGaussianFirst d) (Phrase.ret (vecGaussianSecond d)))
      (vecGaussian_safe d) (statistic, ())) = _
  rw [Marginal.law_bind (vecGaussianFirst d) (Phrase.ret (vecGaussianSecond d))
    (vecGaussian_safe d) (vecGaussianFirst_safe d) (Safe.ret (vecGaussianSecond_safe d))]
  refine (lawMeasure_bind_reading listCarrier (vecCarrier d) _ _
    (Measure.Kernel.deterministic
      (fun nodes : Nodes.denote base =>
        (listToVec (d := d)).eval base (listToVec_pure d) (nodes, ()))
      (listToVec_eval_measurable d))
    fun nodes => ?_).trans ?_
  · show _ = lawMeasure .sfin (vecCarrier d)
      (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Phrase.ret (vecGaussianSecond d))
        (Safe.ret (vecGaussianSecond_safe d)) (Space.Comparison.ofAtomic listCarrier nodes, statistic, ())))
    rw [Meaning.Fold.Laws.ret_everywhere, Meaning.Space.Laws.embed_unit]
    refine Eq.trans (congrArg (Measure.Measure.dirac _) ?_) (lawMeasure_unit (vecCarrier d) _).symm
    have carried := Safe.FirstOrder.toAtomic_meaning
      (Carrier.Space.FirstOrderContext.cons listCarrier
        (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
      (vecCarrier d) (vecGaussianSecond d) (vecGaussianSecond_pure d) (vecGaussianSecond_safe d)
      (Space.Comparison.ofAtomic listCarrier nodes, statistic, ())
    refine Eq.trans ?_ carried.symm
    show (listToVec (d := d)).eval base (listToVec_pure d) (nodes, ()) =
      (vecGaussianSecond d).eval base (vecGaussianSecond_pure d)
        (Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier nodes),
          Space.Comparison.toAtomic rowsCarrier statistic, ())
    rw [Space.Comparison.toAtomic_ofAtomic]
    have hSub := eval_call₁ (listToVec (d := d)) (.var .head) (listToVec_pure d) rfl
      (vecGaussianSecond_pure d)
      ((nodes, Space.Comparison.toAtomic rowsCarrier statistic, ()) : Env base [Nodes, Rows])
    simp only [phrase_eval, Var.get] at hSub
    exact hSub.symm
  · have firstLaw :
        lawMeasure .sfin listCarrier (Marginal.law (vecGaussianFirst d) (vecGaussianFirst_safe d) (statistic, ())) =
          (Law.relate (rowsOf (fitAt d statistic))).map realList realList_measurable := by
      have sub := Safe.Meaning.subst_at nodesDraw nodesDraw_safe
        (call₁ (vecFit d)) (fun | .head => vecFit_safe d) (vecGaussianFirst_safe d)
        (statistic, ()) (fitAt d statistic, ())
        (fun | .head => vecFit_meaning d statistic)
      have lawEq : Marginal.law (vecGaussianFirst d) (vecGaussianFirst_safe d) (statistic, ()) =
          networkCell.drawLaw (fitAt d statistic) :=
        congrArg (Space.Monad.Laws.embed .prob _) sub
      rw [lawEq]
      exact nodesDraw_reading (fitAt d statistic)
    rw [firstLaw, Measure.Measure.bind_deterministic, Measure.Measure.map_comp]
    rfl

noncomputable def obsToSeen (d : Nat) (obs : (space (VecObs d)).Carrier) : Law.Seen :=
  let raw := Space.Comparison.toAtomic (vecObsCarrier d) obs
  ((raw.1.1, ((vecToList (d := d)).eval base (vecToList_pure d) (raw.1.2.1, ()), raw.1.2.2)), raw.2)

private theorem obsRowVal_eval {c : Ctx} (d : Nat) {obsVal : Val c (VecObs d)}
    (obsPure : Pure obsVal) (env : Env base c) (obs : (space (VecObs d)).Carrier)
    (hObs : obsVal.eval base obsPure env = Space.Comparison.toAtomic (vecObsCarrier d) obs) :
    (obsRowVal d obsVal).eval base (obsRowVal_pure d obsPure) env = obsToSeen d obs := by
  unfold obsRowVal obsToSeen
  simp only [phrase_eval]
  refine Prod.ext (Prod.ext (by rw [hObs]) (Prod.ext ?_ (by rw [hObs]))) (by rw [hObs])
  have hSub := eval_call₁ (vecToList (d := d)) (.projectFirst (.projectSecond (.projectFirst obsVal)))
    (vecToList_pure d) obsPure
    (pure_call₁ (vecToList (d := d)) (.projectFirst (.projectSecond (.projectFirst obsVal)))
      (vecToList_pure d) obsPure) env
  simp only [phrase_eval, hObs] at hSub
  exact hSub

theorem vecLikelihood_reading (d : Nat) (obs : (space (VecObs d)).Carrier)
    (v : (Vec d).denote base) :
    (vecCell d).likelihoodAt obs (Space.Comparison.ofAtomic (vecCarrier d) v) =
      Law.likelihood (obsToSeen d obs)
        (reals ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()))) := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons (vecCarrier d)
      (Carrier.Space.FirstOrderContext.cons (context := []) (vecObsCarrier d) True.intro))
    (.real .nonneg) (vecGaussianObs (d := d)) (vecGaussianObs_pure d) (vecGaussianObs_safe d)
    (Space.Comparison.ofAtomic (vecCarrier d) v, obs, ())
  refine (congrArg Real.ENNReal.finite carried).trans ?_
  have eqSub : (vecGaussianObs (d := d)).eval base (vecGaussianObs_pure d)
        (Space.Comparison.toAtomic (vecCarrier d) (Space.Comparison.ofAtomic (vecCarrier d) v),
          Space.Comparison.toAtomic (vecObsCarrier d) obs, ()) =
      rowLikelihood.eval base rowLikelihood_pure
        ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()), obsToSeen d obs, ()) := by
    rw [Space.Comparison.toAtomic_ofAtomic]
    let env2 : Env base [Vec d, VecObs d] := (v, Space.Comparison.toAtomic (vecObsCarrier d) obs, ())
    refine (eval_two rowLikelihood
      ((vecToList (d := d)).subst (call₁ (.var .head))) (obsRowVal d (.var (.tail .head)))
      rowLikelihood_pure (pure_call₁ (vecToList (d := d)) (.var .head) (vecToList_pure d) rfl)
      (obsRowVal_pure d rfl) (vecGaussianObs_pure d) env2).trans ?_
    refine congrArg (rowLikelihood.eval base rowLikelihood_pure) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · have hV := eval_call₁ (vecToList (d := d)) (.var .head) (vecToList_pure d) rfl
        (pure_call₁ (vecToList (d := d)) (.var .head) (vecToList_pure d) rfl) env2
      simp only [phrase_eval, Var.get] at hV
      exact hV
    · exact obsRowVal_eval d rfl env2 obs (by simp only [phrase_eval, Var.get]; rfl)
  exact (congrArg Real.ENNReal.finite eqSub).trans (rowLikelihood_eval _ _)

theorem vecWeight_reading (d : Nat) (obs : (space (VecObs d)).Carrier)
    (statistic : (space Rows).Carrier) :
    (vecCell d).weightAt obs statistic =
      Real.ENNReal.finite (Law.evidence (rowsOf (fitAt d statistic)) (obsToSeen d obs)) := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) (vecObsCarrier d) True.intro))
    (.real .nonneg) (vecRowsWeight (d := d)) (vecRowsWeight_pure d) (vecRowsWeight_safe d)
    (statistic, obs, ())
  refine (congrArg Real.ENNReal.finite carried).trans ?_
  let env2 : Env base [Rows, VecObs d] :=
    (Space.Comparison.toAtomic rowsCarrier statistic, Space.Comparison.toAtomic (vecObsCarrier d) obs, ())
  have eqSub : (vecRowsWeight (d := d)).eval base (vecRowsWeight_pure d) env2 =
      rowsWeight.eval base rowsWeight_pure
        (Space.Comparison.toAtomic rowsCarrier (fitAt d statistic), obsToSeen d obs, ()) := by
    rw [fitAt_atomic]
    refine (eval_two rowsWeight
      (fitTo.subst (two (.var .head) (rulerVec d))) (obsRowVal d (.var (.tail .head)))
      rowsWeight_pure (pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d))
      (obsRowVal_pure d rfl) (vecRowsWeight_pure d) env2).trans ?_
    refine congrArg (rowsWeight.eval base rowsWeight_pure) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · have hF := fitTo_two_eq_fitted (c := [Rows, VecObs d]) d (.var .head) rfl env2
      simp only [phrase_eval, Var.get] at hF
      exact hF
    · exact obsRowVal_eval d rfl env2 obs (by simp only [phrase_eval, Var.get]; rfl)
  have evaluated := Moves.weightRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier (fitAt d statistic), obsToSeen d obs, ())
  simp only [phrase_eval, Var.get] at evaluated
  exact congrArg Real.ENNReal.finite (eqSub.trans evaluated)

theorem vecMove_reading (d : Nat) (obs : (space (VecObs d)).Carrier)
    (statistic : (space Rows).Carrier) :
    rowsOf ((vecCell d).moveAt obs statistic) =
      Law.collapse (rowsOf (fitAt d statistic)) (obsToSeen d obs) := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) (vecObsCarrier d) True.intro))
    rowsCarrier (vecRowsMove (d := d)) (vecRowsMove_pure d) (vecRowsMove_safe d)
    (statistic, obs, ())
  show denoteDecode base RowTy (Space.Comparison.toAtomic rowsCarrier
    (Safe.Meaning.meaning (vecRowsMove (d := d)) (vecRowsMove_safe d) (statistic, obs, ()))) = _
  rw [carried]
  let env2 : Env base [Rows, VecObs d] :=
    (Space.Comparison.toAtomic rowsCarrier statistic, Space.Comparison.toAtomic (vecObsCarrier d) obs, ())
  have eqSub : (vecRowsMove (d := d)).eval base (vecRowsMove_pure d) env2 =
      rowsMove.eval base rowsMove_pure
        (Space.Comparison.toAtomic rowsCarrier (fitAt d statistic), obsToSeen d obs, ()) := by
    rw [fitAt_atomic]
    refine (eval_two rowsMove
      (fitTo.subst (two (.var .head) (rulerVec d))) (obsRowVal d (.var (.tail .head)))
      rowsMove_pure (pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d))
      (obsRowVal_pure d rfl) (vecRowsMove_pure d) env2).trans ?_
    refine congrArg (rowsMove.eval base rowsMove_pure) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · have hF := fitTo_two_eq_fitted (c := [Rows, VecObs d]) d (.var .head) rfl env2
      simp only [phrase_eval, Var.get] at hF
      exact hF
    · exact obsRowVal_eval d rfl env2 obs (by simp only [phrase_eval, Var.get]; rfl)
  have evaluated := Moves.updateRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier (fitAt d statistic), obsToSeen d obs, ())
  simp only [phrase_eval, Var.get] at evaluated
  refine (congrArg (denoteDecode base RowTy) (eqSub.trans evaluated)).trans ?_
  exact denoteDecode_encode base RowTy (Law.collapse (rowsOf (fitAt d statistic)) (obsToSeen d obs))

/-- Certifies exact Bayes conditioning for a fixed-dimension `ℝ^[d]` Gaussian
vector belief cell: weighting `vecGaussian` by a linear-Gaussian observation
density equals scoring by the exact predictive likelihood and updating the
sufficient-statistic rows analytically.

Discharges `CellFamily.Absorbs` for `vecCell d`. -/
theorem vecCell_absorbs (d : Nat) : (vecCell d).Absorbs :=
  (vecCell d).absorbs_of_reading (vecCarrier d) (vecDraws_reading d) fun statistic obs => by
    have reads : (fun v => (vecCell d).likelihoodAt obs
          (Space.Comparison.ofAtomic (vecCarrier d) v)) =
        fun v => Law.likelihood (obsToSeen d obs)
          (reals ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()))) :=
      funext fun v => vecLikelihood_reading d obs v
    have densMeas : Measure.ENNRealMeasurable (vecCarrier d).space
        (fun v => Law.likelihood (obsToSeen d obs)
          (reals ((vecToList (d := d)).eval base (vecToList_pure d) (v, ())))) :=
      Measure.ENNRealMeasurable.comp (Law.likelihood_measurable (obsToSeen d obs))
        (Measure.MeasurableMap.comp reals_measurable (vecToList_eval_measurable d))
    have aeSame : (Law.relate (rowsOf (fitAt d statistic))).AE fun xs =>
        Law.likelihood (obsToSeen d obs)
          (reals ((vecToList (d := d)).eval base (vecToList_pure d) (listToVecRaw d xs, ()))) =
        Law.likelihood (obsToSeen d obs) xs :=
      (Law.relate_length (rowsOf (fitAt d statistic))).mono fun xs hlen => by
        rw [length_fitAt] at hlen
        have encLen : (denoteDecode base (.real .all) (realList xs)).length = d := by
          unfold realList
          rw [denoteDecode_encode, List.length_map]
          exact hlen
        unfold listToVecRaw
        rw [vecToList_listToVec d (realList xs) encLen, reals_realList]
    have movedLen : (rowsOf ((vecCell d).moveAt obs statistic)).length = d := by
      rw [vecMove_reading, Law.length_collapse, length_fitAt]
    refine (congrArg (Measure.Measure.withDensity _) reads).trans ?_
    unfold vecLaw
    rw [vecWeight_reading, fitAt_fixed d _ movedLen, vecMove_reading,
      ← Measure.Measure.map_withDensity (Law.relate (rowsOf (fitAt d statistic)))
        (listToVecRaw d) (listToVecRaw_measurable d) densMeas,
      Measure.Measure.withDensity_congr_ae aeSame,
      relate_weighted, Measure.Measure.map_smul]

theorem vecGaussianStep_reading (d : Nat) (parameter : (space Rows).Carrier)
    (v : (Vec d).denote base) :
    lawMeasure .sfin (vecCarrier d)
        ((vecStepChain d).kernelAt parameter (Space.Comparison.ofAtomic (vecCarrier d) v)) =
      (Law.blockKernel (rowsOf (fitAt d parameter))
        (reals ((vecToList (d := d)).eval base (vecToList_pure d) (v, ())))).map
          (fun grown => listToVecRaw d (grown.drop d))
          (Measure.MeasurableMap.comp (listToVecRaw_measurable d) (drop_measurable d)) := by
  rw [Chain.kernelAt_apply]
  show lawMeasure .sfin (vecCarrier d)
    (Marginal.law (Phrase.bind (vecStepFirst d) (Phrase.ret (vecStepSecond d)))
      (vecGaussianStep_safe d)
      (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())) = _
  rw [Marginal.law_bind (vecStepFirst d) (Phrase.ret (vecStepSecond d))
    (vecGaussianStep_safe d) (vecStepFirst_safe d) (Safe.ret (vecStepSecond_safe d))]
  refine (lawMeasure_bind_reading listCarrier (vecCarrier d) _ _
    (Measure.Kernel.deterministic
      (fun grown : Nodes.denote base => listToVecRaw d ((reals grown).drop d))
      (Measure.MeasurableMap.comp (listToVecRaw_measurable d)
        (Measure.MeasurableMap.comp (drop_measurable d) reals_measurable)))
    fun grown => ?_).trans ?_
  · show _ = lawMeasure .sfin (vecCarrier d)
      (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Phrase.ret (vecStepSecond d))
        (Safe.ret (vecStepSecond_safe d))
        (Space.Comparison.ofAtomic listCarrier grown,
          Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())))
    rw [Meaning.Fold.Laws.ret_everywhere, Meaning.Space.Laws.embed_unit]
    refine Eq.trans (congrArg (Measure.Measure.dirac _) ?_) (lawMeasure_unit (vecCarrier d) _).symm
    have carried := Safe.FirstOrder.toAtomic_meaning
      (Carrier.Space.FirstOrderContext.cons listCarrier
        (Carrier.Space.FirstOrderContext.cons (vecCarrier d)
          (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro)))
      (vecCarrier d) (vecStepSecond d) (vecStepSecond_pure d) (vecStepSecond_safe d)
      (Space.Comparison.ofAtomic listCarrier grown,
        Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())
    refine Eq.trans ?_ carried.symm
    let env3 : Env base [Nodes, Vec d, Rows] :=
      (grown, v, Space.Comparison.toAtomic rowsCarrier parameter, ())
    let dropList : Val [Nodes, Vec d, Rows] Nodes := .app (.app dropAlongFn (rulerVec d)) (.var .head)
    have dropListPure : Pure dropList :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rulerVec_pure d⟩, rfl⟩
    show (listToVec (d := d)).eval base (listToVec_pure d) (realList ((reals grown).drop d), ()) =
      (vecStepSecond d).eval base (vecStepSecond_pure d)
        (Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier grown),
          Space.Comparison.toAtomic (vecCarrier d) (Space.Comparison.ofAtomic (vecCarrier d) v),
          Space.Comparison.toAtomic rowsCarrier parameter, ())
    rw [Space.Comparison.toAtomic_ofAtomic, Space.Comparison.toAtomic_ofAtomic]
    refine Eq.trans ?_ (eval_call₁ (listToVec (d := d)) dropList (listToVec_pure d) dropListPure
      (vecStepSecond_pure d) env3).symm
    refine congrArg (fun x => (listToVec (d := d)).eval base (listToVec_pure d) (x, ())) ?_
    have dropped := dropAlongFn_eval (c := [Nodes, Vec d, Rows]) (α := .real .all) (β := .real .all)
      env3 rfl ((rulerVec (c := [Nodes, Vec d, Rows]) d).eval base (rulerVec_pure d) env3) grown
    rw [rulerVec_length d env3 (rulerVec_pure d)] at dropped
    have eqReals : reals (dropList.eval base dropListPure env3) = (reals grown).drop d := by
      unfold reals dropList
      simp only [phrase_eval, Var.get]
      rw [dropped, List.map_drop]
    rw [← eqReals, realList_reals]
  · have firstLaw :
        lawMeasure .sfin listCarrier
          (Marginal.law (vecStepFirst d) (vecStepFirst_safe d)
            (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())) =
        (Law.blockKernel (rowsOf (fitAt d parameter))
          (reals ((vecToList (d := d)).eval base (vecToList_pure d) (v, ())))).map
            realList realList_measurable := by
      let xNode : (space Nodes).Carrier :=
        Space.Comparison.ofAtomic listCarrier ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()))
      have sub := Safe.Meaning.subst_at growDraw growDraw_safe
        (vecStepSub d) (vecStepSub_safe d)
        (vecStepFirst_safe d) (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())
        (xNode, fitAt d parameter, ())
        (fun
          | .head => by
              have vListPure : Pure (vecStepSub d .head) :=
                pure_call₁ (vecToList (d := d)) (.var .head) (vecToList_pure d) rfl
              have hAtom := Safe.FirstOrder.toAtomic_meaning
                (Carrier.Space.FirstOrderContext.cons (vecCarrier d)
                  (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
                listCarrier (vecStepSub d .head) vListPure (vecStepSub_safe d .head)
                (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())
              have hEq : Space.Comparison.toAtomic listCarrier
                    (Safe.Meaning.meaning (vecStepSub d .head) (vecStepSub_safe d .head)
                      (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())) =
                  Space.Comparison.toAtomic listCarrier xNode := by
                rw [hAtom, Space.Comparison.toAtomic_ofAtomic]
                refine (eval_call₁ (vecToList (d := d)) (.var .head) (vecToList_pure d) rfl vListPure _).trans ?_
                simp only [phrase_eval, Var.get]
                change (vecToList (d := d)).eval base (vecToList_pure d)
                  (Space.Comparison.toAtomic (vecCarrier d) (Space.Comparison.ofAtomic (vecCarrier d) v), ()) = _
                rw [Space.Comparison.toAtomic_ofAtomic]
              have back := congrArg (Space.Comparison.ofAtomic listCarrier) hEq
              rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back
          | .tail .head => by
              have fitBlockPure : Pure (vecStepSub d (.tail .head)) :=
                pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)
              have hAtom := Safe.FirstOrder.toAtomic_meaning
                (Carrier.Space.FirstOrderContext.cons (vecCarrier d)
                  (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
                rowsCarrier (vecStepSub d (.tail .head)) fitBlockPure (vecStepSub_safe d (.tail .head))
                (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())
              have hEq : Space.Comparison.toAtomic rowsCarrier
                    (Safe.Meaning.meaning (vecStepSub d (.tail .head)) (vecStepSub_safe d (.tail .head))
                      (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ())) =
                  Space.Comparison.toAtomic rowsCarrier (fitAt d parameter) := by
                rw [hAtom, fitAt_atomic]
                have hF := fitTo_two_eq_fitted (c := [Vec d, Rows]) d (.var (.tail .head)) rfl
                  (FirstOrder.Values.toAtomicEnvironment
                    (Carrier.Space.FirstOrderContext.cons (vecCarrier d)
                      (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
                    (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ()))
                refine hF.trans ?_
                simp only [phrase_eval, Var.get]
                rfl
              have back := congrArg (Space.Comparison.ofAtomic rowsCarrier) hEq
              rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back)
      have lawEq : Marginal.law (vecStepFirst d) (vecStepFirst_safe d)
            (Space.Comparison.ofAtomic (vecCarrier d) v, parameter, ()) =
          growChain.kernelAt (fitAt d parameter) xNode :=
        (congrArg (Space.Monad.Laws.embed .prob _) sub).trans (Chain.kernelAt_apply growChain _ _).symm
      rw [lawEq]
      exact growDraw_reading (fitAt d parameter) ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()))
    rw [firstLaw, Measure.Measure.bind_deterministic, Measure.Measure.map_comp]
    exact Measure.Measure.map_congr_function _ _ _ (funext fun grown => by rw [reals_realList])

theorem vecCondDraw_reading (d : Nat) (statistic : (space Rows).Carrier)
    (v : (Vec d).denote base) :
    lawMeasure .sfin (vecCarrier d)
        ((vecStepChain d).condAt statistic (Space.Comparison.ofAtomic (vecCarrier d) v)) =
      (Law.blockKernel (rowsOf statistic)
        (reals ((vecToList (d := d)).eval base (vecToList_pure d) (v, ())))).map
          (fun turned => listToVecRaw d (turned.drop d))
          (Measure.MeasurableMap.comp (listToVecRaw_measurable d) (drop_measurable d)) := by
  show lawMeasure .sfin (vecCarrier d)
    (Marginal.law (Phrase.bind (vecCondFirst d) (Phrase.ret (vecCondSecond d)))
      (vecCondDraw_safe d)
      ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())) = _
  rw [Marginal.law_bind (vecCondFirst d) (Phrase.ret (vecCondSecond d))
    (vecCondDraw_safe d) (vecCondFirst_safe d) (Safe.ret (vecCondSecond_safe d))]
  refine (lawMeasure_bind_reading listCarrier (vecCarrier d) _ _
    (Measure.Kernel.deterministic
      (fun turned : Nodes.denote base => listToVecRaw d ((reals turned).drop d))
      (Measure.MeasurableMap.comp (listToVecRaw_measurable d)
        (Measure.MeasurableMap.comp (drop_measurable d) reals_measurable)))
    fun turned => ?_).trans ?_
  · show _ = lawMeasure .sfin (vecCarrier d)
      (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Phrase.ret (vecCondSecond d))
        (Safe.ret (vecCondSecond_safe d))
        (Space.Comparison.ofAtomic listCarrier turned,
          (statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())))
    rw [Meaning.Fold.Laws.ret_everywhere, Meaning.Space.Laws.embed_unit]
    refine Eq.trans (congrArg (Measure.Measure.dirac _) ?_) (lawMeasure_unit (vecCarrier d) _).symm
    have carried := Safe.FirstOrder.toAtomic_meaning
      (Carrier.Space.FirstOrderContext.cons listCarrier
        (Carrier.Space.FirstOrderContext.cons (context := [])
          (Syntax.FirstOrder.product rowsCarrier (vecCarrier d)) True.intro))
      (vecCarrier d) (vecCondSecond d) (vecCondSecond_pure d) (vecCondSecond_safe d)
      (Space.Comparison.ofAtomic listCarrier turned,
        (statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())
    refine Eq.trans ?_ carried.symm
    let env2 : Env base [Nodes, .product Rows (Vec d)] :=
      (turned, (Space.Comparison.toAtomic rowsCarrier statistic, v), ())
    let dropList : Val [Nodes, .product Rows (Vec d)] Nodes := .app (.app dropAlongFn (rulerVec d)) (.var .head)
    have dropListPure : Pure dropList :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, rulerVec_pure d⟩, rfl⟩
    show (listToVec (d := d)).eval base (listToVec_pure d) (realList ((reals turned).drop d), ()) =
      (vecCondSecond d).eval base (vecCondSecond_pure d)
        (Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier turned),
          (Space.Comparison.toAtomic rowsCarrier statistic,
            Space.Comparison.toAtomic (vecCarrier d) (Space.Comparison.ofAtomic (vecCarrier d) v)), ())
    rw [Space.Comparison.toAtomic_ofAtomic, Space.Comparison.toAtomic_ofAtomic]
    refine Eq.trans ?_ (eval_call₁ (listToVec (d := d)) dropList (listToVec_pure d) dropListPure
      (vecCondSecond_pure d) env2).symm
    refine congrArg (fun x => (listToVec (d := d)).eval base (listToVec_pure d) (x, ())) ?_
    have dropped := dropAlongFn_eval (c := [Nodes, .product Rows (Vec d)]) (α := .real .all) (β := .real .all)
      env2 rfl ((rulerVec (c := [Nodes, .product Rows (Vec d)]) d).eval base (rulerVec_pure d) env2) turned
    rw [rulerVec_length d env2 (rulerVec_pure d)] at dropped
    have eqReals : reals (dropList.eval base dropListPure env2) = (reals turned).drop d := by
      unfold reals dropList
      simp only [phrase_eval, Var.get]
      rw [dropped, List.map_drop]
    rw [← eqReals, realList_reals]
  · have firstLaw :
        lawMeasure .sfin listCarrier
          (Marginal.law (vecCondFirst d) (vecCondFirst_safe d)
            ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())) =
        (Law.blockKernel (rowsOf statistic)
          (reals ((vecToList (d := d)).eval base (vecToList_pure d) (v, ())))).map
            realList realList_measurable := by
      let xNode : (space Nodes).Carrier :=
        Space.Comparison.ofAtomic listCarrier ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()))
      have sub := Safe.Meaning.subst_at growDraw growDraw_safe
        (vecCondSub d) (vecCondSub_safe d)
        (vecCondFirst_safe d) ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())
        (xNode, statistic, ())
        (fun
          | .head => by
              have vListPure : Pure (vecCondSub d .head) :=
                pure_call₁ (vecToList (d := d)) _ (vecToList_pure d) rfl
              have hAtom := Safe.FirstOrder.toAtomic_meaning
                (Carrier.Space.FirstOrderContext.cons (context := [])
                  (Syntax.FirstOrder.product rowsCarrier (vecCarrier d)) True.intro)
                listCarrier (vecCondSub d .head) vListPure (vecCondSub_safe d .head)
                ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())
              have hEq : Space.Comparison.toAtomic listCarrier
                    (Safe.Meaning.meaning (vecCondSub d .head) (vecCondSub_safe d .head)
                      ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())) =
                  Space.Comparison.toAtomic listCarrier xNode := by
                rw [hAtom, Space.Comparison.toAtomic_ofAtomic]
                refine (eval_call₁ (vecToList (d := d)) (.projectSecond (.var .head))
                  (vecToList_pure d) rfl vListPure _).trans ?_
                simp only [phrase_eval, Var.get]
                change (vecToList (d := d)).eval base (vecToList_pure d)
                  (Space.Comparison.toAtomic (vecCarrier d) (Space.Comparison.ofAtomic (vecCarrier d) v), ()) = _
                rw [Space.Comparison.toAtomic_ofAtomic]
              have back := congrArg (Space.Comparison.ofAtomic listCarrier) hEq
              rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back
          | .tail .head => by
              let headVar : Var [.product Rows (Vec d)] (.product Rows (Vec d)) := .head
              have h1 := Safe.Rules.projectFirst_apply (.var headVar)
                (Safe.projectFirst (Safe.var headVar)) (Safe.var headVar)
                ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())
              have h2 := Safe.Values.var_apply headVar (Safe.var headVar)
                ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ())
              exact h1.trans (congrArg Prod.fst h2))
      have lawEq : Marginal.law (vecCondFirst d) (vecCondFirst_safe d)
            ((statistic, Space.Comparison.ofAtomic (vecCarrier d) v), ()) =
          growChain.kernelAt statistic xNode :=
        (congrArg (Space.Monad.Laws.embed .prob _) sub).trans (Chain.kernelAt_apply growChain _ _).symm
      rw [lawEq]
      exact growDraw_reading statistic ((vecToList (d := d)).eval base (vecToList_pure d) (v, ()))
    rw [firstLaw, Measure.Measure.bind_deterministic, Measure.Measure.map_comp]
    exact Measure.Measure.map_congr_function _ _ _ (funext fun turned => by rw [reals_realList])

theorem vecStepExtend_rows (d : Nat) (statistic parameter : (space Rows).Carrier) :
    let ext : (space Rows).Carrier × (space Rows).Carrier := (vecStepChain d).extendAt statistic parameter
    let grown := rowsOf (fitAt d statistic) ++ rowsOf (fitAt d parameter)
    ((rowsOf ext.1 ++ rowsOf ext.2).map toRow =
      ((toNetwork grown).reverseAlong (blockWord d d)).rows) ∧
      (rowsOf ext.1).length = d := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
    (Syntax.FirstOrder.product rowsCarrier rowsCarrier) (vecStepExtend (d := d))
    (vecStepExtend_pure d) (vecStepExtend_safe d) (statistic, parameter, ())
  let paramRaw := Space.Comparison.toAtomic rowsCarrier (fitAt d parameter)
  let grownRaw := denoteEncode base RowTy (rowsOf (fitAt d statistic) ++ rowsOf (fitAt d parameter))
  let env2 : Env base [Rows, Rows] :=
    (Space.Comparison.toAtomic rowsCarrier statistic,
      Space.Comparison.toAtomic rowsCarrier parameter, ())
  have evalEq : (vecStepExtend (d := d)).eval base (vecStepExtend_pure d) env2 =
      newestRows.eval base newestRows_pure (grownRaw, paramRaw, ()) := by
    let fittedBlock : Val [Rows, Rows] Rows := fitTo.subst (two (.var (.tail .head)) (rulerVec d))
    let fittedRows : Val [Rows, Rows] Rows := fitTo.subst (two (.var .head) (rulerVec d))
    have hFitP : fittedBlock.eval base
        (pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)) env2 = paramRaw := by
      have h := fitTo_two_eq_fitted (c := [Rows, Rows]) d (.var (.tail .head)) rfl env2
      simp only [phrase_eval, Var.get] at h
      exact h.trans (fitAt_atomic d parameter).symm
    have hFitS : fittedRows.eval base
        (pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)) env2 =
        Space.Comparison.toAtomic rowsCarrier (fitAt d statistic) := by
      have h := fitTo_two_eq_fitted (c := [Rows, Rows]) d (.var .head) rfl env2
      simp only [phrase_eval, Var.get] at h
      exact h.trans (fitAt_atomic d statistic).symm
    refine (eval_two newestRows (.app (.app appendFn fittedRows) fittedBlock) fittedBlock
      newestRows_pure
      (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,
        pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)⟩,
        pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)⟩)
      (pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d))
      (vecStepExtend_pure d) env2).trans ?_
    refine congrArg (newestRows.eval base newestRows_pure) (Prod.ext ?_ (Prod.ext hFitP rfl))
    simp only [phrase_eval]
    have hApp := appendFn_eval (c := [Rows, Rows]) (α := RowTy) env2 rfl
      (fittedRows.eval base (pure_two fitTo (.var .head) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)) env2)
      (fittedBlock.eval base (pure_two fitTo (.var (.tail .head)) (rulerVec d) fitTo_pure rfl (rulerVec_pure d)) env2)
    rw [hFitS, hFitP] at hApp ⊢
    have hEnc := congrArg (denoteEncode base RowTy) hApp
    rwa [denoteEncode_decode] at hEnc
  have newest := newestRows_eval grownRaw paramRaw
  have hGrownDecode : denoteDecode base RowTy grownRaw =
      rowsOf (fitAt d statistic) ++ rowsOf (fitAt d parameter) :=
    denoteDecode_encode base RowTy _
  have hParamDecode : denoteDecode base RowTy paramRaw = rowsOf (fitAt d parameter) := rfl
  have hTurn : turnCount (denoteDecode base RowTy grownRaw) (denoteDecode base RowTy paramRaw) = d := by
    rw [hGrownDecode, hParamDecode]
    unfold turnCount
    rw [List.length_append, length_fitAt, length_fitAt]
    omega
  have hKeep : keepCount (denoteDecode base RowTy grownRaw) (denoteDecode base RowTy paramRaw) = d := by
    unfold keepCount
    rw [hTurn, hGrownDecode, List.length_append, length_fitAt, length_fitAt]
    omega
  have hPair : Space.Comparison.toAtomic (Syntax.FirstOrder.product rowsCarrier rowsCarrier)
        ((vecStepChain d).extendAt statistic parameter) =
      newestRows.eval base newestRows_pure (grownRaw, paramRaw, ()) :=
    carried.trans evalEq
  have h1 : rowsOf ((vecStepChain d).extendAt statistic parameter).1 =
      denoteDecode base RowTy (newestRows.eval base newestRows_pure (grownRaw, paramRaw, ())).1 :=
    congrArg (denoteDecode base RowTy) (congrArg Prod.fst hPair)
  have h2 : rowsOf ((vecStepChain d).extendAt statistic parameter).2 =
      denoteDecode base RowTy (newestRows.eval base newestRows_pure (grownRaw, paramRaw, ())).2 :=
    congrArg (denoteDecode base RowTy) (congrArg Prod.snd hPair)
  rw [hTurn, hKeep, hGrownDecode] at newest
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    exact newest.1
  · rw [h1, newest.2, List.length_take]
    have hWholeLen : (denoteDecode base RowTy (newestRows.eval base newestRows_pure (grownRaw, paramRaw, ())).1 ++
        denoteDecode base RowTy (newestRows.eval base newestRows_pure (grownRaw, paramRaw, ())).2).length =
        d + d := by
      have hL := congrArg List.length newest.1
      rw [List.length_map] at hL
      rw [hL]
      exact (Probability.Analysis.Gaussian.Network.length_reverseAlong _ _).trans
        ((length_toNetwork _).trans (by rw [List.length_append, length_fitAt, length_fitAt]))
    rw [hWholeLen]
    omega

/-- Certifies exact forward-backward inversion for a fixed-dimension `ℝ^[d]`
linear-Gaussian Markov transition: marginalizing out the prior vector yields
the exact marginal rows for the next state together with a conditional Gaussian
back-sampling kernel for the prior state.

Discharges `Chain.Flips` for `vecStepChain d`. -/
theorem vecStepChain_flips (d : Nat) : (vecStepChain d).Flips := fun statistic parameter => by
  refine flips_of_reading (vecCarrier d) (vecCarrier d) ?_
  let ext : (space Rows).Carrier × (space Rows).Carrier := (vecStepChain d).extendAt statistic parameter
  let grownRows := rowsOf (fitAt d statistic) ++ rowsOf (fitAt d parameter)
  let rootR := rowsOf ext.1
  let backR := rowsOf ext.2
  obtain ⟨hTurnedRows, hRootLen⟩ := vecStepExtend_rows d statistic parameter
  have hFitRoot : fitAt d ext.1 = ext.1 := fitAt_fixed d ext.1 hRootLen
  let dropTakePair : List Measure.Real.Carrier → (Vec d).denote base × (Vec d).denote base :=
    fun xs => (listToVecRaw d (xs.drop d), listToVecRaw d (xs.take d))
  have dropTakeMeas : Measure.MeasurableMap Law.Nodes
      (Syntax.FirstOrder.product (vecCarrier d) (vecCarrier d)).space dropTakePair :=
    Measure.Space.pair_measurable
      (Measure.MeasurableMap.comp (listToVecRaw_measurable d) (drop_measurable d))
      (Measure.MeasurableMap.comp (listToVecRaw_measurable d) (take_measurable d))
  let takeDropPair : List Measure.Real.Carrier → (Vec d).denote base × (Vec d).denote base :=
    fun xs => (listToVecRaw d (xs.take d), listToVecRaw d (xs.drop d))
  have takeDropMeas : Measure.MeasurableMap Law.Nodes
      (Syntax.FirstOrder.product (vecCarrier d) (vecCarrier d)).space takeDropPair :=
    Measure.Space.pair_measurable
      (Measure.MeasurableMap.comp (listToVecRaw_measurable d) (take_measurable d))
      (Measure.MeasurableMap.comp (listToVecRaw_measurable d) (drop_measurable d))
  have lhsEq :
      (lawMeasure .sfin (vecCarrier d) ((vecCell d).drawLaw statistic)).bind
          (parentFirst (vecCarrier d) (vecCarrier d) ((vecStepChain d).kernelAt parameter)) =
        (Law.relate grownRows).map dropTakePair dropTakeMeas := by
    rw [vecDraws_reading, vecLaw, Measure.Measure.bind_map, ← Law.relate_entry, Measure.Measure.map_bind]
    refine Measure.Measure.bind_congr_ae _
      ((Law.relate_length (rowsOf (fitAt d statistic))).mono fun front hLen => ?_)
    rw [length_fitAt] at hLen
    have encLen : (denoteDecode base (.real .all) (realList front)).length = d := by
      unfold realList
      rw [denoteDecode_encode, List.length_map]
      exact hLen
    show parentFirst (vecCarrier d) (vecCarrier d) ((vecStepChain d).kernelAt parameter)
        (listToVecRaw d front) =
      (Law.blockKernel (rowsOf (fitAt d parameter)) front).map dropTakePair dropTakeMeas
    rw [parentFirst_apply, vecGaussianStep_reading]
    unfold listToVecRaw
    rw [vecToList_listToVec d (realList front) encLen, reals_realList, Measure.Measure.map_comp]
    refine Measure.Measure.map_congr_on _
      (Law.blockKernel_starts (rowsOf (fitAt d parameter)) front) _ dropTakeMeas
      fun grown starts => ?_
    obtain ⟨rest, rfl⟩ := starts
    show (listToVecRaw d ((front ++ rest).drop d), listToVecRaw d front) =
      (listToVecRaw d ((front ++ rest).drop d), listToVecRaw d ((front ++ rest).take d))
    rw [List.take_left' hLen]
  have rhsEq :
      (lawMeasure .sfin (vecCarrier d) ((vecStepChain d).root.drawLaw ext.1)).bind
          (childFirst (vecCarrier d) (vecCarrier d) ((vecStepChain d).condAt ext.2)) =
        (Law.relate grownRows).map dropTakePair dropTakeMeas := by
    have hDrawRoot :
        lawMeasure .sfin (vecCarrier d) ((vecStepChain d).root.drawLaw ext.1) =
          (Law.relate rootR).map (listToVecRaw d) (listToVecRaw_measurable d) := by
      show lawMeasure .sfin (vecCarrier d) ((vecCell d).drawLaw ext.1) = _
      rw [vecDraws_reading d ext.1, vecLaw, hFitRoot]
    rw [hDrawRoot, Measure.Measure.bind_map]
    have step1 :
        (Law.relate rootR).bind
            ((childFirst (vecCarrier d) (vecCarrier d) ((vecStepChain d).condAt ext.2)).precomp
              (listToVecRaw d) (listToVecRaw_measurable d)) =
          ((Law.relate rootR).bind (Law.blockKernel backR)).map takeDropPair takeDropMeas := by
      rw [Measure.Measure.map_bind]
      refine Measure.Measure.bind_congr_ae _
        ((Law.relate_length rootR).mono fun kept hLen => ?_)
      rw [hRootLen] at hLen
      have encLen : (denoteDecode base (.real .all) (realList kept)).length = d := by
        unfold realList
        rw [denoteDecode_encode, List.length_map]
        exact hLen
      show childFirst (vecCarrier d) (vecCarrier d) ((vecStepChain d).condAt ext.2)
          (listToVecRaw d kept) =
        (Law.blockKernel backR kept).map takeDropPair takeDropMeas
      rw [childFirst_apply, vecCondDraw_reading]
      unfold listToVecRaw
      rw [vecToList_listToVec d (realList kept) encLen, reals_realList, Measure.Measure.map_comp]
      refine Measure.Measure.map_congr_on _
        (Law.blockKernel_starts backR kept) _ takeDropMeas
        fun turned starts => ?_
      obtain ⟨rest, rfl⟩ := starts
      show (listToVecRaw d kept, listToVecRaw d ((kept ++ rest).drop d)) =
        (listToVecRaw d ((kept ++ rest).take d), listToVecRaw d ((kept ++ rest).drop d))
      rw [List.take_left' hLen]
    rw [step1, Law.relate_entry, ← relate_turned (blockWord d d) grownRows (rootR ++ backR) hTurnedRows,
      Measure.Measure.map_comp]
    refine Measure.Measure.map_congr_on _ (Law.relate_length grownRows) _ dropTakeMeas
      fun grown hLen => ?_
    have hLen' : grown.length = d + d := by
      rw [hLen]
      unfold grownRows
      rw [List.length_append, length_fitAt, length_fitAt]
    have hTakeLen : (grown.take d).length = d := by rw [List.length_take]; omega
    have hDropLen : (grown.drop d).length = d := by rw [List.length_drop]; omega
    have moved := permute_blockWord (grown.take d) (grown.drop d) hTakeLen hDropLen
    rw [List.take_append_drop] at moved
    show takeDropPair (permute (blockWord d d) grown) = dropTakePair grown
    unfold takeDropPair dropTakePair
    rw [moved, List.take_left' hDropLen, List.drop_left' hDropLen]
  exact lhsEq.trans rhsEq.symm

end Laws

end RePPL.Inference.Marginal.Distributions.GaussianVector

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
