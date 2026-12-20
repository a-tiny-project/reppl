module

public import RePPL.Ch.Meaning.Memo.Translate.Sound
public import RePPL.Ch.Meaning.Memo.Translate.Typed
public import RePPL.Ch.Meaning.Fix.StateLoop
public import RePPL.Ch.Meaning.Safe.List
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Surface.Canonical
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Mass-preserving store-passing simulation for promoted state loops

When a promoted general recursion `promote (fix init body)` reads a recursive
memo table (for example, `fragments` calling `grammarProb` with `frag?`), the
store-passing translation threads a store `S` through the compiled CPS state
loop `Code.stateFix init' (outcome step')` and replaces table reads by calls to
a probability-graded fetch variable `fetch : (K × S) → Thunk (Prob (V × S))`.

Because `fetch` is a free variable in the translated `memRec` body, `Typed.Total`
cannot assume `fetch` is a consistent memo table on all of `Set.univ`. However,
whenever the loop's control flow does not branch on the data read from the table,
a `Mask`-indexed bisimulation between `step₁` and `step₂` proves that every
iteration `n` has the exact same termination mass (`stateLoop_mass_eq_of_related`).
Summing over `n` yields `SFinite.mass (Code.stateFix init' (outcome step')) = 1`
for every store and every `fetch` in `Set.univ`, proving
`Safe (Code.promote (Code.stateFix init' (outcome step'))) Measure.Set.univ`
directly at `.prob` with zero `Phrase.normalizeTotal`. -/

namespace RePPL.Ch.Meaning.Memo.Translate.Mass

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

/-! ### Coupled state-loop mass equality -/

private theorem nonempty_of_isProbability {α : Type} {S : Measure.Space α} {m : Measure.Measure S}
    (h : Measure.Measure.IsProbability m) : Nonempty α :=
  Classical.byContradiction fun empty => by
    have eq : Measure.Set.univ (α := α) = Measure.Set.empty := by
      funext x
      exact propext ⟨fun _ => False.elim (empty ⟨x⟩), False.elim⟩
    have zeroUniv : m Measure.Set.univ = Real.ENNReal.zero := by
      rw [eq]
      exact m.toOuterMeasure.empty
    exact h.to_normalizable.2 zeroUniv

private theorem map_terminal_firstExit {X Y : Space.{0, 0} SFinite.realSource}
    (step : SFinite.FamilyHom X (Space.sum X Y)) (n : Nat) :
    Hom.comp (SFinite.map (Space.terminate Y)) (SFinite.firstExit step n) =
      match n with
      | 0 => Hom.comp (SFinite.extend (Space.copair (SFinite.zeroFamily X (Space.terminal SFinite.realSource))
          (Hom.constant Y _ (SFinite.pure (Space.terminal SFinite.realSource) ())))) step
      | k + 1 => Hom.comp (SFinite.extend (Space.copair
          (Hom.comp (SFinite.map (Space.terminate Y)) (SFinite.firstExit step k))
          (SFinite.zeroFamily Y (Space.terminal SFinite.realSource)))) step := by
  cases n with
  | zero =>
      apply Hom.ext
      intro x
      change SFinite.map (Space.terminate Y)
        (SFinite.bind (step x) (Space.copair (SFinite.zeroFamily X Y) (SFinite.unit Y))) = _
      rw [SFinite.map_bind]
      refine SFinite.bind_congr rfl fun outcome => ?_
      cases outcome with
      | inl a => exact SFinite.map_zero _
      | inr y => exact SFinite.map_pure _ _
  | succ k =>
      apply Hom.ext
      intro x
      change SFinite.map (Space.terminate Y)
        (SFinite.bind (step x) (Space.copair (SFinite.firstExit step k) (SFinite.zeroFamily Y Y))) = _
      rw [SFinite.map_bind]
      refine SFinite.bind_congr rfl fun outcome => ?_
      cases outcome with
      | inl a => rfl
      | inr y => exact SFinite.map_zero _

/-- Two state loops whose steps preserve continuation expectations across a
state relation `R` and ignore terminal outputs have identical total mass on
every `R`-related pair of initial states. -/
@[trust_claim] theorem stateLoop_mass_eq_of_related
    {X₁ Y₁ X₂ Y₂ : Space.{0, 0} SFinite.realSource}
    (step₁ : SFinite.FamilyHom X₁ (Space.sum X₁ Y₁))
    (step₂ : SFinite.FamilyHom X₂ (Space.sum X₂ Y₂))
    (R : X₁.Carrier → X₂.Carrier → Prop)
    (stepRel : ∀ x₁ x₂, R x₁ x₂ →
      ∀ (k₁ : SFinite.FamilyHom (Space.sum X₁ Y₁) (Space.terminal SFinite.realSource))
        (k₂ : SFinite.FamilyHom (Space.sum X₂ Y₂) (Space.terminal SFinite.realSource)),
        (∀ a b, R a b → k₁ (Sum.inl a) = k₂ (Sum.inl b)) →
        (∀ y₁ y₂, k₁ (Sum.inr y₁) = k₂ (Sum.inr y₂)) →
        SFinite.bind (step₁ x₁) k₁ = SFinite.bind (step₂ x₂) k₂)
    {x₁ : X₁.Carrier} {x₂ : X₂.Carrier} (related : R x₁ x₂) :
    SFinite.mass Y₁ (SFinite.least (SFinite.stateLoop step₁) x₁) =
      SFinite.mass Y₂ (SFinite.least (SFinite.stateLoop step₂) x₂) := by
  have exitEq : ∀ n x₁ x₂, R x₁ x₂ →
      SFinite.map (Space.terminate Y₁) (SFinite.firstExit step₁ n x₁) =
        SFinite.map (Space.terminate Y₂) (SFinite.firstExit step₂ n x₂) := by
    intro n
    induction n with
    | zero =>
        intro x₁ x₂ rel
        have h₁ := congrArg (fun f => f x₁) (map_terminal_firstExit step₁ 0)
        have h₂ := congrArg (fun f => f x₂) (map_terminal_firstExit step₂ 0)
        exact h₁.trans ((stepRel x₁ x₂ rel _ _ (fun _ _ _ => rfl) (fun _ _ => rfl)).trans h₂.symm)
    | succ k ih =>
        intro x₁ x₂ rel
        have h₁ := congrArg (fun f => f x₁) (map_terminal_firstExit step₁ (k + 1))
        have h₂ := congrArg (fun f => f x₂) (map_terminal_firstExit step₂ (k + 1))
        exact h₁.trans ((stepRel x₁ x₂ rel _ _
          (fun a b relAB => ih a b relAB) (fun _ _ => rfl)).trans h₂.symm)
  have discardEq :
      SFinite.map (Space.terminate Y₁) (SFinite.least (SFinite.stateLoop step₁) x₁) =
        SFinite.map (Space.terminate Y₂) (SFinite.least (SFinite.stateLoop step₂) x₂) := by
    rw [SFinite.least_stateLoop step₁, SFinite.least_stateLoop step₂,
      SFinite.sum_apply, SFinite.sum_apply, SFinite.map_sum, SFinite.map_sum]
    exact congrArg SFinite.Law.sum (funext fun n => exitEq n x₁ x₂ related)
  rw [SFinite.discard, SFinite.discard] at discardEq
  exact SFinite.score_injective discardEq

/-! ### Type masks and context masks -/

/-- Elementwise relation on lists. -/
inductive ListRel {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : ListRel R [] []
  | cons {a b : α} {as bs : List α} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.refl {α : Type} {R : α → α → Prop} (h : ∀ x, R x x) : ∀ xs, ListRel R xs xs
  | [] => .nil
  | x :: xs => .cons (h x) (ListRel.refl h xs)

/-- A structural mask over a `λCh` type indicating which sub-components must
agree exactly (`exact`) and which may differ arbitrarily (`any`). -/
inductive Mask : Ty → Type where
  | exact {ty : Ty} : Mask ty
  | any {ty : Ty} : Mask ty
  | prod {a b : Ty} : Mask a → Mask b → Mask (.product a b)
  | sum {a b : Ty} : Mask a → Mask b → Mask (.sum a b)
  | list {a : Ty} : Mask a → Mask (.list a)

/-- The binary relation on carriers induced by a `Mask`. -/
def Mask.Rel : {ty : Ty} → Mask ty → (Space.Types.space ty).Carrier → (Space.Types.space ty).Carrier → Prop
  | _, .exact, x, y => x = y
  | _, .any, _, _ => True
  | _, .prod m₁ m₂, x, y => m₁.Rel x.1 y.1 ∧ m₂.Rel x.2 y.2
  | _, .sum m₁ m₂, x, y =>
      match x, y with
      | .inl a, .inl b => m₁.Rel a b
      | .inr a, .inr b => m₂.Rel a b
      | _, _ => False
  | _, .list m, x, y =>
      ListRel m.Rel (FirstOrder.List.decode x) (FirstOrder.List.decode y)

theorem Mask.refl : {ty : Ty} → (m : Mask ty) → ∀ x, m.Rel x x
  | _, .exact, _ => rfl
  | _, .any, _ => trivial
  | _, .prod m₁ m₂, x => ⟨m₁.refl x.1, m₂.refl x.2⟩
  | _, .sum m₁ m₂, x => by
      cases x with
      | inl a => exact m₁.refl a
      | inr b => exact m₂.refl b
  | _, .list m, x => ListRel.refl m.refl _

/-- Context alignment relating source binders to target binders via masks,
allowing dropped source tables (`skipLeft`) and extra target fetches (`skipRight`). -/
inductive EnvMask : Ctx → Ctx → Type where
  | nil : EnvMask [] []
  | keep {Γ Δ : Ctx} {ty : Ty} (m : Mask ty) : EnvMask Γ Δ → EnvMask (ty :: Γ) (ty :: Δ)
  | skipLeft {Γ Δ : Ctx} (ty : Ty) : EnvMask Γ Δ → EnvMask (ty :: Γ) Δ
  | skipRight {Γ Δ : Ctx} (ty : Ty) : EnvMask Γ Δ → EnvMask Γ (ty :: Δ)

/-- Environment relation induced by an `EnvMask`. -/
def EnvMask.Rel : {Γ Δ : Ctx} → EnvMask Γ Δ →
    (Space.Types.environment Γ).Carrier → (Space.Types.environment Δ).Carrier → Prop
  | _, _, .nil, _, _ => True
  | _, _, .keep m rest, e₁, e₂ => m.Rel e₁.1 e₂.1 ∧ rest.Rel e₁.2 e₂.2
  | _, _, .skipLeft _ rest, e₁, e₂ => rest.Rel e₁.2 e₂
  | _, _, .skipRight _ rest, e₁, e₂ => rest.Rel e₁ e₂.2

/-- Every target environment admits a related source environment. -/
def EnvMask.Surj {Γ Δ : Ctx} (em : EnvMask Γ Δ) : Prop :=
  ∀ e₂, ∃ e₁, em.Rel e₁ e₂

theorem EnvMask.surj_nil : EnvMask.nil.Surj := fun _ => ⟨(), trivial⟩

theorem EnvMask.surj_keep {Γ Δ : Ctx} {ty : Ty} {m : Mask ty} {rest : EnvMask Γ Δ}
    (h : rest.Surj) : (rest.keep m).Surj := fun e₂ =>
  let ⟨e₁, rel⟩ := h e₂.2
  ⟨(e₂.1, e₁), m.refl e₂.1, rel⟩

theorem EnvMask.surj_skipRight {Γ Δ : Ctx} {ty : Ty} {rest : EnvMask Γ Δ}
    (h : rest.Surj) : (rest.skipRight ty).Surj := fun e₂ => h e₂.2

theorem EnvMask.surj_skipLeft {Γ Δ : Ctx} {ty : Ty} {rest : EnvMask Γ Δ}
    (inhab : Nonempty (Space.Types.space ty).Carrier) (h : rest.Surj) :
    (rest.skipLeft ty).Surj := fun e₂ =>
  let ⟨w⟩ := inhab
  let ⟨e₁, rel⟩ := h e₂
  ⟨(w, e₁), rel⟩

/-- Proof that a `λCh` carrier is inhabited, built for dropped table contexts. -/
theorem nonempty_of_canonical {ty : Ty} (c : Measurable.Canonical ty) :
    Nonempty (Space.Types.space ty).Carrier :=
  ⟨Safe.Meaning.meaning c.value (Safe.of_pure c.pure Measure.Set.univ) ()⟩

theorem nonempty_arrow {k v : Ty} (hv : Nonempty (Space.Types.space v).Carrier) :
    Nonempty (Space.Types.space (.arrow k v)).Carrier :=
  let ⟨w⟩ := hv
  ⟨Hom.constant _ _ w⟩

theorem nonempty_sum_unit {v : Ty} :
    Nonempty (Space.Types.space (.sum .unit v)).Carrier :=
  ⟨Sum.inl ()⟩

theorem nonempty_thunk_prob {v : Ty} (hv : Nonempty (Space.Types.space v).Carrier) :
    Nonempty (Space.Types.space (.thunk .prob v)).Carrier :=
  let ⟨w⟩ := hv
  ⟨Probability.QuasiBorel.Probability.pure _ w⟩

theorem nonempty_thunk_sfin {v : Ty} :
    Nonempty (Space.Types.space (.thunk .sfin v)).Carrier :=
  ⟨SFinite.zero _⟩

theorem nonempty_product {a b : Ty} (ha : Nonempty (Space.Types.space a).Carrier)
    (hb : Nonempty (Space.Types.space b).Carrier) :
    Nonempty (Space.Types.space (.product a b)).Carrier :=
  let ⟨wa⟩ := ha
  let ⟨wb⟩ := hb
  ⟨(wa, wb)⟩

/-- Variable alignment witness inside an `EnvMask`. -/
inductive VarRel : {Γ Δ : Ctx} → EnvMask Γ Δ → {ty : Ty} → Mask ty → Var Γ ty → Var Δ ty → Prop where
  | head {Γ Δ : Ctx} {ty : Ty} {m : Mask ty} {rest : EnvMask Γ Δ} :
      VarRel (rest.keep m) m .head .head
  | tailKeep {Γ Δ : Ctx} {hd ty : Ty} {mHd : Mask hd} {m : Mask ty} {rest : EnvMask Γ Δ}
      {v₁ : Var Γ ty} {v₂ : Var Δ ty} :
      VarRel rest m v₁ v₂ → VarRel (rest.keep mHd) m (.tail v₁) (.tail v₂)
  | skipLeft {Γ Δ : Ctx} {hd ty : Ty} {m : Mask ty} {rest : EnvMask Γ Δ}
      {v₁ : Var Γ ty} {v₂ : Var Δ ty} :
      VarRel rest m v₁ v₂ → VarRel (rest.skipLeft hd) m (.tail v₁) v₂
  | skipRight {Γ Δ : Ctx} {hd ty : Ty} {m : Mask ty} {rest : EnvMask Γ Δ}
      {v₁ : Var Γ ty} {v₂ : Var Δ ty} :
      VarRel rest m v₁ v₂ → VarRel (rest.skipRight hd) m v₁ (.tail v₂)

theorem VarRel.lookup {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {v₁ : Var Γ ty} {v₂ : Var Δ ty} (h : VarRel em m v₁ v₂) :
    ∀ {e₁ e₂}, em.Rel e₁ e₂ → m.Rel (Space.Types.lookup v₁ e₁) (Space.Types.lookup v₂ e₂) := by
  induction h with
  | head => intro e₁ e₂ rel; exact rel.1
  | tailKeep _ ih => intro e₁ e₂ rel; exact ih rel.2
  | skipLeft _ ih => intro e₁ e₂ rel; exact ih rel
  | skipRight _ ih => intro e₁ e₂ rel; exact ih rel

/-- Partial renaming extracting only `Mask.exact` variables from an `EnvMask`. -/
def EnvMask.exactDrop : {Γ Δ : Ctx} → EnvMask Γ Δ → PartialRenaming Γ Δ
  | _, _, .nil, _, v => nomatch v
  | _, _, .keep .exact rest, _, v => PartialRenaming.lift rest.exactDrop v
  | _, _, .keep .any _, _, .head => none
  | _, _, .keep .any rest, _, .tail inner => Var.tail <$> rest.exactDrop inner
  | _, _, .keep (.prod _ _) _, _, .head => none
  | _, _, .keep (.prod _ _) rest, _, .tail inner => Var.tail <$> rest.exactDrop inner
  | _, _, .keep (.sum _ _) _, _, .head => none
  | _, _, .keep (.sum _ _) rest, _, .tail inner => Var.tail <$> rest.exactDrop inner
  | _, _, .keep (.list _) _, _, .head => none
  | _, _, .keep (.list _) rest, _, .tail inner => Var.tail <$> rest.exactDrop inner
  | _, _, .skipLeft _ _, _, .head => none
  | _, _, .skipLeft _ rest, _, .tail inner => rest.exactDrop inner
  | _, _, .skipRight _ rest, _, v => Var.tail <$> rest.exactDrop v

theorem EnvMask.exactDrop_lookup : {Γ Δ : Ctx} → (em : EnvMask Γ Δ) →
    ∀ {ty : Ty} (v₁ : Var Γ ty) (v₂ : Var Δ ty),
      em.exactDrop v₁ = some v₂ →
      ∀ {e₁ e₂}, em.Rel e₁ e₂ → Space.Types.lookup v₁ e₁ = Space.Types.lookup v₂ e₂
  | _, _, .nil, _, v₁, _, _, _, _, _ => nomatch v₁
  | _, _, .keep .exact rest, _, .head, v₂, eq, _, _, rel => by
      simp only [exactDrop, PartialRenaming.lift] at eq
      cases eq
      exact rel.1
  | _, _, .keep .exact rest, _, .tail inner, v₂, eq, _, _, rel => by
      simp only [exactDrop, PartialRenaming.lift] at eq
      cases h : rest.exactDrop inner with
      | none => rw [h] at eq; cases eq
      | some w =>
          rw [h] at eq
          cases eq
          exact exactDrop_lookup rest inner w h rel.2
  | _, _, .keep .any _, _, .head, _, eq, _, _, _ => by cases eq
  | _, _, .keep .any rest, _, .tail inner, v₂, eq, _, _, rel => by
      simp only [exactDrop] at eq
      cases h : rest.exactDrop inner with
      | none => rw [h] at eq; cases eq
      | some w => rw [h] at eq; cases eq; exact exactDrop_lookup rest inner w h rel.2
  | _, _, .keep (.prod _ _) _, _, .head, _, eq, _, _, _ => by cases eq
  | _, _, .keep (.prod _ _) rest, _, .tail inner, v₂, eq, _, _, rel => by
      simp only [exactDrop] at eq
      cases h : rest.exactDrop inner with
      | none => rw [h] at eq; cases eq
      | some w => rw [h] at eq; cases eq; exact exactDrop_lookup rest inner w h rel.2
  | _, _, .keep (.sum _ _) _, _, .head, _, eq, _, _, _ => by cases eq
  | _, _, .keep (.sum _ _) rest, _, .tail inner, v₂, eq, _, _, rel => by
      simp only [exactDrop] at eq
      cases h : rest.exactDrop inner with
      | none => rw [h] at eq; cases eq
      | some w => rw [h] at eq; cases eq; exact exactDrop_lookup rest inner w h rel.2
  | _, _, .keep (.list _) _, _, .head, _, eq, _, _, _ => by cases eq
  | _, _, .keep (.list _) rest, _, .tail inner, v₂, eq, _, _, rel => by
      simp only [exactDrop] at eq
      cases h : rest.exactDrop inner with
      | none => rw [h] at eq; cases eq
      | some w => rw [h] at eq; cases eq; exact exactDrop_lookup rest inner w h rel.2
  | _, _, .skipLeft _ _, _, .head, _, eq, _, _, _ => by cases eq
  | _, _, .skipLeft _ rest, _, .tail inner, v₂, eq, _, _, rel =>
      exactDrop_lookup rest inner v₂ eq rel
  | _, _, .skipRight _ rest, _, v₁, v₂, eq, _, _, rel => by
      simp only [exactDrop] at eq
      cases h : rest.exactDrop v₁ with
      | none => rw [h] at eq; cases eq
      | some w => rw [h] at eq; cases eq; exact exactDrop_lookup rest v₁ w h rel

/-! ### Semantic mass-preserving simulation for values and code -/

/-- Value relation: safe values whose denotations are `Mask.Rel`-related on
every `EnvMask`-related environment pair. -/
def ValSim {Γ Δ : Ctx} (em : EnvMask Γ Δ) {ty : Ty} (m : Mask ty)
    (v₁ : Val Γ ty) (v₂ : Val Δ ty) : Prop :=
  ∃ (s₁ : Safe v₁ Measure.Set.univ) (s₂ : Safe v₂ Measure.Set.univ),
    ∀ e₁ e₂, em.Rel e₁ e₂ → m.Rel (Safe.Meaning.meaning v₁ s₁ e₁) (Safe.Meaning.meaning v₂ s₂ e₂)

/-- Code relation: safe store-passing code `c₂` preserves continuation
expectations into `Unit` against `c₁` modulo `Mask m` on the result and
ignoring the threaded store `S`. -/
def CodeSim (S : Ty) {Γ Δ : Ctx} (em : EnvMask Γ Δ) {grade : Grade} {ty : Ty} (m : Mask ty)
    (c₁ : Code Γ grade ty) (c₂ : Code (S :: Δ) grade (.product ty S)) : Prop :=
  ∃ (s₁ : Safe c₁ Measure.Set.univ) (s₂ : Safe c₂ Measure.Set.univ),
    ∀ e₁ e₂, em.Rel e₁ e₂ →
      ∀ (store : (Space.Types.space S).Carrier)
        (k₁ : SFinite.FamilyHom (Space.Types.space ty) (Space.terminal SFinite.realSource))
        (k₂ : SFinite.FamilyHom (Space.Types.space (.product ty S)) (Space.terminal SFinite.realSource)),
        (∀ x₁ x₂ store', m.Rel x₁ x₂ → k₁ x₁ = k₂ (x₂, store')) →
        SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning c₁ s₁ e₁)) k₁ =
          SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space (.product ty S))
            (Safe.Meaning.meaning c₂ s₂ (store, e₂))) k₂

/-- Store-free code simulation for subtrees kept by `Translates.kept` that may
still reference masked variables such as the CPS continuation stack. -/
def PureCodeSim {Γ Δ : Ctx} (em : EnvMask Γ Δ) {grade : Grade} {ty : Ty} (m : Mask ty)
    (c₁ : Code Γ grade ty) (c₂ : Code Δ grade ty) : Prop :=
  ∃ (s₁ : Safe c₁ Measure.Set.univ) (s₂ : Safe c₂ Measure.Set.univ),
    ∀ e₁ e₂, em.Rel e₁ e₂ →
      ∀ (k₁ k₂ : SFinite.FamilyHom (Space.Types.space ty) (Space.terminal SFinite.realSource)),
        (∀ x₁ x₂, m.Rel x₁ x₂ → k₁ x₁ = k₂ x₂) →
        SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning c₁ s₁ e₁)) k₁ =
          SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning c₂ s₂ e₂)) k₂

namespace ValSim

theorem any {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {v₁ : Val Γ ty} {v₂ : Val Δ ty}
    (s₁ : Safe v₁ Measure.Set.univ) (s₂ : Safe v₂ Measure.Set.univ) :
    ValSim em .any v₁ v₂ :=
  ⟨s₁, s₂, fun _ _ _ => trivial⟩

theorem var {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {v₁ : Var Γ ty} {v₂ : Var Δ ty} (h : VarRel em m v₁ v₂) :
    ValSim em m (.var v₁) (.var v₂) :=
  ⟨Safe.var v₁, Safe.var v₂, fun _ _ rel => by
    rw [Safe.Values.var_apply, Safe.Values.var_apply]
    exact h.lookup rel⟩

theorem of_exact {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {v₁ : Val Γ ty} {v₂ : Val Δ ty}
    (found : PartialRenaming.renameOption v₁ em.exactDrop = some v₂)
    (s₁ : Safe v₁ Measure.Set.univ) (s₂ : Safe v₂ Measure.Set.univ) :
    ValSim em m v₁ v₂ :=
  ⟨s₁, s₂, fun e₁ e₂ rel => by
    have eq := Safe.PartialRenaming.meaning_at v₁ v₂ em.exactDrop found s₁ s₂ e₁ e₂
      (fun boundVar targetVar h => em.exactDrop_lookup boundVar targetVar h rel)
    rw [eq]
    exact m.refl _⟩

theorem pair {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty} {m₁ : Mask a} {m₂ : Mask b}
    {x₁ : Val Γ a} {x₂ : Val Δ a} {y₁ : Val Γ b} {y₂ : Val Δ b}
    (hx : ValSim em m₁ x₁ x₂) (hy : ValSim em m₂ y₁ y₂) :
    ValSim em (.prod m₁ m₂) (.pair x₁ y₁) (.pair x₂ y₂) := by
  obtain ⟨sx₁, sx₂, rx⟩ := hx
  obtain ⟨sy₁, sy₂, ry⟩ := hy
  refine ⟨Safe.pair sx₁ sy₁, Safe.pair sx₂ sy₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.pair_apply x₁ y₁ _ sx₁ sy₁, Safe.Rules.pair_apply x₂ y₂ _ sx₂ sy₂]
  exact ⟨rx e₁ e₂ rel, ry e₁ e₂ rel⟩

theorem pair_exact {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty}
    {x₁ : Val Γ a} {x₂ : Val Δ a} {y₁ : Val Γ b} {y₂ : Val Δ b}
    (hx : ValSim em .exact x₁ x₂) (hy : ValSim em .exact y₁ y₂) :
    ValSim em .exact (.pair x₁ y₁) (.pair x₂ y₂) := by
  obtain ⟨sx₁, sx₂, rx⟩ := hx
  obtain ⟨sy₁, sy₂, ry⟩ := hy
  refine ⟨Safe.pair sx₁ sy₁, Safe.pair sx₂ sy₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.pair_apply x₁ y₁ _ sx₁ sy₁, Safe.Rules.pair_apply x₂ y₂ _ sx₂ sy₂]
  exact Prod.ext (rx e₁ e₂ rel) (ry e₁ e₂ rel)

theorem projectFirst {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty} {m₁ : Mask a} {m₂ : Mask b}
    {p₁ : Val Γ (.product a b)} {p₂ : Val Δ (.product a b)}
    (hp : ValSim em (.prod m₁ m₂) p₁ p₂) :
    ValSim em m₁ (.projectFirst p₁) (.projectFirst p₂) := by
  obtain ⟨sp₁, sp₂, rp⟩ := hp
  refine ⟨Safe.projectFirst sp₁, Safe.projectFirst sp₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.projectFirst_apply p₁ _ sp₁, Safe.Rules.projectFirst_apply p₂ _ sp₂]
  exact (rp e₁ e₂ rel).1

theorem projectFirst_exact {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty}
    {p₁ : Val Γ (.product a b)} {p₂ : Val Δ (.product a b)}
    (hp : ValSim em .exact p₁ p₂) :
    ValSim em .exact (.projectFirst p₁) (.projectFirst p₂) := by
  obtain ⟨sp₁, sp₂, rp⟩ := hp
  refine ⟨Safe.projectFirst sp₁, Safe.projectFirst sp₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.projectFirst_apply p₁ _ sp₁, Safe.Rules.projectFirst_apply p₂ _ sp₂]
  exact congrArg Prod.fst (rp e₁ e₂ rel)

theorem projectSecond {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty} {m₁ : Mask a} {m₂ : Mask b}
    {p₁ : Val Γ (.product a b)} {p₂ : Val Δ (.product a b)}
    (hp : ValSim em (.prod m₁ m₂) p₁ p₂) :
    ValSim em m₂ (.projectSecond p₁) (.projectSecond p₂) := by
  obtain ⟨sp₁, sp₂, rp⟩ := hp
  refine ⟨Safe.projectSecond sp₁, Safe.projectSecond sp₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.projectSecond_apply p₁ _ sp₁, Safe.Rules.projectSecond_apply p₂ _ sp₂]
  exact (rp e₁ e₂ rel).2

theorem projectSecond_exact {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty}
    {p₁ : Val Γ (.product a b)} {p₂ : Val Δ (.product a b)}
    (hp : ValSim em .exact p₁ p₂) :
    ValSim em .exact (.projectSecond p₁) (.projectSecond p₂) := by
  obtain ⟨sp₁, sp₂, rp⟩ := hp
  refine ⟨Safe.projectSecond sp₁, Safe.projectSecond sp₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.projectSecond_apply p₁ _ sp₁, Safe.Rules.projectSecond_apply p₂ _ sp₂]
  exact congrArg Prod.snd (rp e₁ e₂ rel)

theorem inl {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty} {m₁ : Mask a} {m₂ : Mask b}
    {x₁ : Val Γ a} {x₂ : Val Δ a} (hx : ValSim em m₁ x₁ x₂) :
    ValSim em (.sum m₁ m₂) (.inl x₁) (.inl x₂) := by
  obtain ⟨sx₁, sx₂, rx⟩ := hx
  refine ⟨Safe.inl sx₁, Safe.inl sx₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.inl_apply x₁ _ sx₁, Safe.Rules.inl_apply x₂ _ sx₂]
  exact rx e₁ e₂ rel

theorem inr {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b : Ty} {m₁ : Mask a} {m₂ : Mask b}
    {x₁ : Val Γ b} {x₂ : Val Δ b} (hx : ValSim em m₂ x₁ x₂) :
    ValSim em (.sum m₁ m₂) (.inr x₁) (.inr x₂) := by
  obtain ⟨sx₁, sx₂, rx⟩ := hx
  refine ⟨Safe.inr sx₁, Safe.inr sx₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.inr_apply x₁ _ sx₁, Safe.Rules.inr_apply x₂ _ sx₂]
  exact rx e₁ e₂ rel

theorem listNil {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a : Ty} {m : Mask a} :
    ValSim em (.list m) (Phrase.listNil (context := Γ) (element := a))
      (Phrase.listNil (context := Δ) (element := a)) :=
  ⟨Safe.listNil, Safe.listNil, fun _ _ _ => by
    rw [Safe.Rules.listNil_apply, Safe.Rules.listNil_apply]
    simp only [Mask.Rel, FirstOrder.List.decode_encode]
    exact ListRel.nil⟩

theorem listCons {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a : Ty} {m : Mask a}
    {h₁ : Val Γ a} {h₂ : Val Δ a} {t₁ : Val Γ (.list a)} {t₂ : Val Δ (.list a)}
    (hh : ValSim em m h₁ h₂) (ht : ValSim em (.list m) t₁ t₂) :
    ValSim em (.list m) (Phrase.listCons h₁ t₁) (Phrase.listCons h₂ t₂) := by
  obtain ⟨sh₁, sh₂, rh⟩ := hh
  obtain ⟨st₁, st₂, rt⟩ := ht
  refine ⟨Safe.listCons sh₁ st₁, Safe.listCons sh₂ st₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Rules.listCons_apply h₁ t₁ _ sh₁ st₁, Safe.Rules.listCons_apply h₂ t₂ _ sh₂ st₂]
  simp only [Mask.Rel, FirstOrder.List.decode_encode]
  exact ListRel.cons (rh e₁ e₂ rel) (rt e₁ e₂ rel)

theorem listView {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a : Ty} {m : Mask a}
    {xs₁ : Val Γ (.list a)} {xs₂ : Val Δ (.list a)} (hxs : ValSim em (.list m) xs₁ xs₂) :
    ValSim em (.sum .exact (.prod m (.list m))) (Phrase.listView xs₁) (Phrase.listView xs₂) := by
  obtain ⟨s₁, s₂, rxs⟩ := hxs
  have u₁ : Safe (Phrase.listView xs₁) Measure.Set.univ := Safe.unroll s₁
  have u₂ : Safe (Phrase.listView xs₂) Measure.Set.univ := Safe.unroll s₂
  refine ⟨u₁, u₂, fun e₁ e₂ rel => ?_⟩
  have a₁ := Safe.List.listViewOn_apply xs₁ u₁ s₁ ⟨e₁, trivial⟩
  have a₂ := Safe.List.listViewOn_apply xs₂ u₂ s₂ ⟨e₂, trivial⟩
  rw [← Safe.Meaning.meaning_apply, ← Safe.Meaning.meaning_apply] at a₁
  rw [← Safe.Meaning.meaning_apply, ← Safe.Meaning.meaning_apply] at a₂
  rw [a₁, a₂]
  have f : ListRel m.Rel (FirstOrder.List.decode (Safe.Meaning.meaning xs₁ s₁ e₁))
      (FirstOrder.List.decode (Safe.Meaning.meaning xs₂ s₂ e₂)) := rxs e₁ e₂ rel
  generalize FirstOrder.List.decode (Safe.Meaning.meaning xs₁ s₁ e₁) = l₁ at f ⊢
  generalize FirstOrder.List.decode (Safe.Meaning.meaning xs₂ s₂ e₂) = l₂ at f ⊢
  cases f with
  | nil => exact rfl
  | cons hr ht =>
      refine ⟨hr, ?_⟩
      simp only [Mask.Rel, FirstOrder.List.decode_encode]
      exact ht

theorem valueSumCases {Γ Δ : Ctx} {em : EnvMask Γ Δ} {a b ty : Ty}
    {mA : Mask a} {mB : Mask b} {m : Mask ty}
    {s₁ : Val Γ (.sum a b)} {s₂ : Val Δ (.sum a b)}
    {l₁ : Val (a :: Γ) ty} {l₂ : Val (a :: Δ) ty}
    {r₁ : Val (b :: Γ) ty} {r₂ : Val (b :: Δ) ty}
    (hs : ValSim em (.sum mA mB) s₁ s₂)
    (hl : ValSim (em.keep mA) m l₁ l₂)
    (hr : ValSim (em.keep mB) m r₁ r₂) :
    ValSim em m (.valueSumCases s₁ l₁ r₁) (.valueSumCases s₂ l₂ r₂) := by
  obtain ⟨ss₁, ss₂, rs⟩ := hs
  obtain ⟨sl₁, sl₂, rl⟩ := hl
  obtain ⟨sr₁, sr₂, rr⟩ := hr
  refine ⟨Safe.valueSumCases ss₁ (Safe.safe_restrict _ (fun _ _ => trivial) sl₁)
      (Safe.safe_restrict _ (fun _ _ => trivial) sr₁),
    Safe.valueSumCases ss₂ (Safe.safe_restrict _ (fun _ _ => trivial) sl₂)
      (Safe.safe_restrict _ (fun _ _ => trivial) sr₂), fun e₁ e₂ rel => ?_⟩
  rw [Safe.Values.valueSumCases_apply s₁ l₁ r₁ _ ss₁ sl₁ sr₁,
    Safe.Values.valueSumCases_apply s₂ l₂ r₂ _ ss₂ sl₂ sr₂,
    Space.Operations.sumCases_apply, Space.Operations.sumCases_apply]
  have r := rs e₁ e₂ rel
  cases h₁ : Safe.Meaning.meaning s₁ ss₁ e₁ <;> cases h₂ : Safe.Meaning.meaning s₂ ss₂ e₂ <;>
    simp only [h₁, h₂, Mask.Rel] at r
  · exact rl (_, e₁) (_, e₂) ⟨r, rel⟩
  · exact rr (_, e₁) (_, e₂) ⟨r, rel⟩

theorem ite {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {c₁ : Val Γ .bool} {c₂ : Val Δ .bool}
    {t₁ : Val Γ ty} {t₂ : Val Δ ty} {f₁ : Val Γ ty} {f₂ : Val Δ ty}
    (hc : ValSim em .exact c₁ c₂) (ht : ValSim em m t₁ t₂) (hf : ValSim em m f₁ f₂) :
    ValSim em m (.ite c₁ t₁ f₁) (.ite c₂ t₂ f₂) := by
  obtain ⟨sc₁, sc₂, rc⟩ := hc
  obtain ⟨st₁, st₂, rt⟩ := ht
  obtain ⟨sf₁, sf₂, rf⟩ := hf
  refine ⟨Safe.ite sc₁ st₁ sf₁, Safe.ite sc₂ st₂ sf₂, fun e₁ e₂ rel => ?_⟩
  rw [Safe.Values.ite_apply c₁ t₁ f₁ _ sc₁ st₁ sf₁, Safe.Values.ite_apply c₂ t₂ f₂ _ sc₂ st₂ sf₂]
  have eq := rc e₁ e₂ rel
  rw [eq]
  cases Safe.Meaning.meaning c₂ sc₂ e₂
  · exact rf e₁ e₂ rel
  · exact rt e₁ e₂ rel

end ValSim

namespace PureCodeSim

theorem probAny {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty}
    {c₁ : Code Γ .prob ty} {c₂ : Code Δ .prob ty}
    (s₁ : Safe c₁ Measure.Set.univ) (s₂ : Safe c₂ Measure.Set.univ) :
    PureCodeSim em .any c₁ c₂ := by
  refine ⟨s₁, s₂, fun e₁ e₂ _ k₁ k₂ agree => ?_⟩
  have prob₁ : Measure.Measure.IsProbability
      (Space.Monad.Laws.embed .prob (Space.Types.space ty) (Safe.Meaning.meaning c₁ s₁ e₁)).val :=
    SFinite.ofProbability_probability _
  have prob₂ : Measure.Measure.IsProbability
      (Space.Monad.Laws.embed .prob (Space.Types.space ty) (Safe.Meaning.meaning c₂ s₂ e₂)).val :=
    SFinite.ofProbability_probability _
  obtain ⟨witness⟩ := nonempty_of_isProbability prob₁
  have const₁ : k₁ = Hom.constant _ _ (k₁ witness) := by
    apply Hom.ext
    intro x₁
    exact (agree x₁ witness trivial).trans (agree witness witness trivial).symm
  have const₂ : k₂ = Hom.constant _ _ (k₁ witness) := by
    apply Hom.ext
    intro x₂
    exact (agree witness x₂ trivial).symm
  rw [const₁, const₂, SFinite.bind_probability_const _ prob₁, SFinite.bind_probability_const _ prob₂]

theorem of_exact {Γ Δ : Ctx} {em : EnvMask Γ Δ} {grade : Grade} {ty : Ty} {m : Mask ty}
    {c₁ : Code Γ grade ty} {c₂ : Code Δ grade ty}
    (found : PartialRenaming.renameOption c₁ em.exactDrop = some c₂)
    (s₁ : Safe c₁ Measure.Set.univ) (s₂ : Safe c₂ Measure.Set.univ) :
    PureCodeSim em m c₁ c₂ :=
  ⟨s₁, s₂, fun e₁ e₂ rel k₁ k₂ agree => by
    have eq := Safe.PartialRenaming.meaning_at c₁ c₂ em.exactDrop found s₁ s₂ e₁ e₂
      (fun boundVar targetVar h => em.exactDrop_lookup boundVar targetVar h rel)
    rw [eq]
    exact SFinite.bind_congr rfl fun x => agree x x (m.refl x)⟩

theorem ret {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {v₁ : Val Γ ty} {v₂ : Val Δ ty} (hv : ValSim em m v₁ v₂) :
    PureCodeSim em m (.ret v₁) (.ret v₂) := by
  obtain ⟨sv₁, sv₂, rv⟩ := hv
  refine ⟨Safe.ret sv₁, Safe.ret sv₂, fun e₁ e₂ rel k₁ k₂ agree => ?_⟩
  rw [Safe.Rules.ret_everywhere_of v₁ _ sv₁ e₁, Safe.Rules.ret_everywhere_of v₂ _ sv₂ e₂,
    Space.Laws.embed_unit, Space.Laws.embed_unit, SFinite.pure_bind, SFinite.pure_bind]
  exact agree _ _ (rv e₁ e₂ rel)

theorem lift {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {c₁ : Code Γ .prob ty} {c₂ : Code Δ .prob ty} (hc : PureCodeSim em m c₁ c₂) :
    PureCodeSim em m (.lift c₁) (.lift c₂) := by
  obtain ⟨sc₁, sc₂, rc⟩ := hc
  refine ⟨Safe.lift sc₁, Safe.lift sc₂, fun e₁ e₂ rel k₁ k₂ agree => ?_⟩
  change SFinite.bind (Safe.Meaning.meaning (.lift c₁) (Safe.lift sc₁) e₁) k₁ =
    SFinite.bind (Safe.Meaning.meaning (.lift c₂) (Safe.lift sc₂) e₂) k₂
  rw [Sound.lift_embed c₁ _ sc₁ e₁, Sound.lift_embed c₂ _ sc₂ e₂]
  exact rc e₁ e₂ rel k₁ k₂ agree

theorem bind {Γ Δ : Ctx} {em : EnvMask Γ Δ} {leftGrade rightGrade : Grade}
    {a b : Ty} {mA : Mask a} {mB : Mask b}
    {first₁ : Code Γ leftGrade a} {rest₁ : Code (a :: Γ) rightGrade b}
    {first₂ : Code Δ leftGrade a} {rest₂ : Code (a :: Δ) rightGrade b}
    (hf : PureCodeSim em mA first₁ first₂)
    (hr : PureCodeSim (em.keep mA) mB rest₁ rest₂) :
    PureCodeSim em mB (.bind first₁ rest₁) (.bind first₂ rest₂) := by
  obtain ⟨sf₁, sf₂, rf⟩ := hf
  obtain ⟨sr₁, sr₂, rr⟩ := hr
  refine ⟨Safe.bind sf₁ sr₁, Safe.bind sf₂ sr₂, fun e₁ e₂ rel k₁ k₂ agree => ?_⟩
  have bind₁ := Safe.Meaning.bind_embed_everywhere first₁ rest₁ (Safe.bind sf₁ sr₁) sf₁ sr₁ e₁
  have bind₂ := Safe.Meaning.bind_embed_everywhere first₂ rest₂ (Safe.bind sf₂ sr₂) sf₂ sr₂ e₂
  refine (congrArg (fun law => SFinite.bind law k₁) bind₁).trans
    ((?_ : _ = _).trans (congrArg (fun law => SFinite.bind law k₂) bind₂).symm)
  rw [SFinite.bind_assoc, SFinite.bind_assoc]
  exact rf e₁ e₂ rel
    (Hom.comp (SFinite.extend k₁) (Hom.comp (Space.Monad.Laws.embed rightGrade _)
      (Hom.comp (Safe.Meaning.meaning rest₁ sr₁)
        (Space.pair (Hom.identity _) (Hom.constant _ _ e₁)))))
    (Hom.comp (SFinite.extend k₂) (Hom.comp (Space.Monad.Laws.embed rightGrade _)
      (Hom.comp (Safe.Meaning.meaning rest₂ sr₂)
        (Space.pair (Hom.identity _) (Hom.constant _ _ e₂)))))
    fun x₁ x₂ rx => rr (x₁, e₁) (x₂, e₂) ⟨rx, rel⟩ k₁ k₂ agree

theorem sumCases {Γ Δ : Ctx} {em : EnvMask Γ Δ} {grade : Grade}
    {a b ty : Ty} {mA : Mask a} {mB : Mask b} {m : Mask ty}
    {s₁ : Val Γ (.sum a b)} {s₂ : Val Δ (.sum a b)}
    {l₁ : Code (a :: Γ) grade ty} {l₂ : Code (a :: Δ) grade ty}
    {r₁ : Code (b :: Γ) grade ty} {r₂ : Code (b :: Δ) grade ty}
    (hs : ValSim em (.sum mA mB) s₁ s₂)
    (hl : PureCodeSim (em.keep mA) m l₁ l₂)
    (hr : PureCodeSim (em.keep mB) m r₁ r₂) :
    PureCodeSim em m (.sumCases s₁ l₁ r₁) (.sumCases s₂ l₂ r₂) := by
  obtain ⟨ss₁, ss₂, rs⟩ := hs
  obtain ⟨sl₁, sl₂, rl⟩ := hl
  obtain ⟨sr₁, sr₂, rr⟩ := hr
  refine ⟨Safe.sumCases ss₁ (Safe.safe_restrict _ (fun _ _ => trivial) sl₁)
      (Safe.safe_restrict _ (fun _ _ => trivial) sr₁),
    Safe.sumCases ss₂ (Safe.safe_restrict _ (fun _ _ => trivial) sl₂)
      (Safe.safe_restrict _ (fun _ _ => trivial) sr₂),
    fun e₁ e₂ rel k₁ k₂ agree => ?_⟩
  rw [Safe.Meaning.sumCases_everywhere s₁ l₁ r₁ _ ss₁ sl₁ sr₁ e₁,
    Safe.Meaning.sumCases_everywhere s₂ l₂ r₂ _ ss₂ sl₂ sr₂ e₂,
    Space.Operations.sumCases_apply, Space.Operations.sumCases_apply]
  have r := rs e₁ e₂ rel
  cases h₁ : Safe.Meaning.meaning s₁ ss₁ e₁ <;> cases h₂ : Safe.Meaning.meaning s₂ ss₂ e₂ <;>
    simp only [h₁, h₂, Mask.Rel] at r
  · exact rl (_, e₁) (_, e₂) ⟨r, rel⟩ k₁ k₂ agree
  · exact rr (_, e₁) (_, e₂) ⟨r, rel⟩ k₁ k₂ agree

end PureCodeSim

namespace CodeSim

theorem of_keep {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {grade : Grade} {ty : Ty} {m : Mask ty}
    {c₁ : Code Γ grade ty} {c₂ : Code Δ grade ty} (h : PureCodeSim em m c₁ c₂) :
    CodeSim S em m c₁ (keep c₂) := by
  obtain ⟨s₁, s₂, rc⟩ := h
  have ksSafe : Safe (keep (store := S) c₂) Measure.Set.univ := Sound.keep_safe s₂
  have weakSafe : Safe (c₂.weaken S) Measure.Set.univ := Safe.rename c₂ (Renaming.weaken S) s₂
  have retSafe : Safe (Code.ret (context := ty :: S :: Δ) (.pair (.var .head) (.var (.tail .head))))
      Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var .head) (Safe.var (.tail .head)))
  refine ⟨s₁, ksSafe, fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  have keepEq :
      SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space (.product ty S))
          (Safe.Meaning.meaning (keep (store := S) c₂) ksSafe (store, e₂))) k₂ =
        SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space ty)
          (Safe.Meaning.meaning c₂ s₂ e₂))
          (Hom.comp k₂ (Space.pair (Hom.identity _) (Hom.constant _ _ store))) := by
    cases grade with
    | prob =>
        have bindEq := Safe.Meaning.bind_embed_everywhere (c₂.weaken S)
          (Code.ret (.pair (.var .head) (.var (.tail .head)))) ksSafe weakSafe retSafe (store, e₂)
        refine (congrArg (fun law => SFinite.bind law k₂) bindEq).trans ?_
        rw [Safe.Meaning.weaken c₂ s₂ weakSafe, SFinite.bind_assoc]
        refine SFinite.bind_congr rfl fun x => ?_
        change SFinite.bind (Space.Monad.Laws.embed .prob (Space.Types.space (.product ty S))
          (Safe.Meaning.meaning _ retSafe (x, store, e₂))) k₂ = _
        rw [Safe.Rules.ret_everywhere_of _ retSafe
            (Safe.pair (Safe.var .head) (Safe.var (.tail .head))) (x, store, e₂),
          Space.Laws.embed_unit, SFinite.pure_bind,
          Safe.Rules.pair_apply _ _ _ (Safe.var .head) (Safe.var (.tail .head)),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
    | sfin =>
        have bindEq := Safe.Meaning.bind_embed_everywhere (c₂.weaken S)
          (Phrase.lift (Code.ret (.pair (.var .head) (.var (.tail .head))))) ksSafe weakSafe
          (Safe.lift retSafe) (store, e₂)
        refine (congrArg (fun law => SFinite.bind law k₂) bindEq).trans ?_
        rw [Safe.Meaning.weaken c₂ s₂ weakSafe, SFinite.bind_assoc]
        refine SFinite.bind_congr rfl fun x => ?_
        change SFinite.bind (Safe.Meaning.meaning (.lift _) (Safe.lift retSafe) (x, store, e₂)) k₂ = _
        rw [Sound.lift_embed _ (Safe.lift retSafe) retSafe (x, store, e₂),
          Safe.Rules.ret_everywhere_of _ retSafe
            (Safe.pair (Safe.var .head) (Safe.var (.tail .head))) (x, store, e₂),
          Space.Laws.embed_unit, SFinite.pure_bind,
          Safe.Rules.pair_apply _ _ _ (Safe.var .head) (Safe.var (.tail .head)),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
  exact (rc e₁ e₂ rel k₁ (Hom.comp k₂ (Space.pair (Hom.identity _) (Hom.constant _ _ store)))
    (fun x₁ x₂ rx => agree x₁ x₂ store rx)).trans keepEq.symm

/-- Any two safe probability-graded computations agree modulo `Mask.any`: both
have mass one, so binding against any continuation independent of the result
produces the same constant law. -/
theorem probAny {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty}
    {c₁ : Code Γ .prob ty} {c₂ : Code (S :: Δ) .prob (.product ty S)}
    (s₁ : Safe c₁ Measure.Set.univ) (s₂ : Safe c₂ Measure.Set.univ) :
    CodeSim S em .any c₁ c₂ := by
  refine ⟨s₁, s₂, fun e₁ e₂ _ store k₁ k₂ agree => ?_⟩
  have prob₁ : Measure.Measure.IsProbability
      (Space.Monad.Laws.embed .prob (Space.Types.space ty) (Safe.Meaning.meaning c₁ s₁ e₁)).val :=
    SFinite.ofProbability_probability _
  have prob₂ : Measure.Measure.IsProbability
      (Space.Monad.Laws.embed .prob (Space.Types.space (.product ty S))
        (Safe.Meaning.meaning c₂ s₂ (store, e₂))).val :=
    SFinite.ofProbability_probability _
  obtain ⟨witness⟩ := nonempty_of_isProbability prob₁
  have const₁ : k₁ = Hom.constant _ _ (k₁ witness) := by
    apply Hom.ext
    intro x₁
    exact (agree x₁ witness store trivial).trans (agree witness witness store trivial).symm
  have const₂ : k₂ = Hom.constant _ _ (k₁ witness) := by
    apply Hom.ext
    intro p
    exact (agree witness p.1 p.2 trivial).symm
  rw [const₁, const₂, SFinite.bind_probability_const _ prob₁, SFinite.bind_probability_const _ prob₂]

theorem ret {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {v₁ : Val Γ ty} {v₂ : Val Δ ty} (hv : ValSim em m v₁ v₂) :
    CodeSim S em m (.ret v₁) (.ret (.pair (v₂.weaken S) (.var .head))) := by
  obtain ⟨sv₁, sv₂, rv⟩ := hv
  have weakSafe : Safe (v₂.weaken S) Measure.Set.univ := Safe.rename _ _ sv₂
  have pairSafe : Safe (Phrase.pair (v₂.weaken S) (.var .head)) Measure.Set.univ :=
    Safe.pair weakSafe (Safe.var _)
  have s₂ : Safe (Code.ret (.pair (v₂.weaken S) (.var .head))) Measure.Set.univ :=
    Safe.ret pairSafe
  refine ⟨Safe.ret sv₁, s₂, fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  rw [Safe.Rules.ret_everywhere_of v₁ _ sv₁ e₁,
    Safe.Rules.ret_everywhere_of _ s₂ pairSafe (store, e₂),
    Space.Laws.embed_unit, Space.Laws.embed_unit, SFinite.pure_bind, SFinite.pure_bind,
    Safe.Rules.pair_apply (v₂.weaken S) (.var .head) pairSafe weakSafe (Safe.var _),
    Safe.Values.var_apply, Safe.Meaning.weaken v₂ sv₂ weakSafe]
  exact agree _ _ store (rv e₁ e₂ rel)

theorem lift {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {ty : Ty} {m : Mask ty}
    {c₁ : Code Γ .prob ty} {c₂ : Code (S :: Δ) .prob (.product ty S)}
    (hc : CodeSim S em m c₁ c₂) :
    CodeSim S em m (.lift c₁) (.lift c₂) := by
  obtain ⟨sc₁, sc₂, rc⟩ := hc
  refine ⟨Safe.lift sc₁, Safe.lift sc₂, fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  change SFinite.bind (Safe.Meaning.meaning (.lift c₁) (Safe.lift sc₁) e₁) k₁ =
    SFinite.bind (Safe.Meaning.meaning (.lift c₂) (Safe.lift sc₂) (store, e₂)) k₂
  rw [Sound.lift_embed c₁ _ sc₁ e₁, Sound.lift_embed c₂ _ sc₂ (store, e₂)]
  exact rc e₁ e₂ rel store k₁ k₂ agree

theorem of_exact {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {grade : Grade} {ty : Ty} {m : Mask ty}
    {c₁ : Code Γ grade ty} {c₂ : Code Δ grade ty}
    (found : PartialRenaming.renameOption c₁ em.exactDrop = some c₂)
    (s₁ : Safe c₁ Measure.Set.univ) (s₂ : Safe c₂ Measure.Set.univ) :
    CodeSim S em m c₁ (keep c₂) := by
  have ksSafe : Safe (keep (store := S) c₂) Measure.Set.univ := Sound.keep_safe s₂
  have weakSafe : Safe (c₂.weaken S) Measure.Set.univ := Safe.rename c₂ (Renaming.weaken S) s₂
  refine ⟨s₁, ksSafe, fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  have eq := Safe.PartialRenaming.meaning_at c₁ c₂ em.exactDrop found s₁ s₂ e₁ e₂
    (fun boundVar targetVar h => em.exactDrop_lookup boundVar targetVar h rel)
  have retSafe : Safe (Code.ret (context := ty :: S :: Δ) (.pair (.var .head) (.var (.tail .head))))
      Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var .head) (Safe.var (.tail .head)))
  cases grade with
  | prob =>
      have bindEq := Safe.Meaning.bind_embed_everywhere (c₂.weaken S)
        (Code.ret (.pair (.var .head) (.var (.tail .head)))) ksSafe weakSafe retSafe (store, e₂)
      refine (?_ : _ = _).trans (congrArg (fun law => SFinite.bind law k₂) bindEq).symm
      rw [Safe.Meaning.weaken c₂ s₂ weakSafe, SFinite.bind_assoc, eq]
      refine SFinite.bind_congr rfl fun x => ?_
      change k₁ x = SFinite.bind (Space.Monad.Laws.embed .prob (Space.Types.space (.product ty S))
        (Safe.Meaning.meaning _ retSafe (x, store, e₂))) k₂
      rw [Safe.Rules.ret_everywhere_of _ retSafe
          (Safe.pair (Safe.var .head) (Safe.var (.tail .head))) (x, store, e₂),
        Space.Laws.embed_unit, SFinite.pure_bind,
        Safe.Rules.pair_apply _ _ _ (Safe.var .head) (Safe.var (.tail .head)),
        Safe.Values.var_apply, Safe.Values.var_apply]
      exact agree x x store (m.refl x)
  | sfin =>
      have bindEq := Safe.Meaning.bind_embed_everywhere (c₂.weaken S)
        (Phrase.lift (Code.ret (.pair (.var .head) (.var (.tail .head))))) ksSafe weakSafe
        (Safe.lift retSafe) (store, e₂)
      refine (?_ : _ = _).trans (congrArg (fun law => SFinite.bind law k₂) bindEq).symm
      rw [Safe.Meaning.weaken c₂ s₂ weakSafe, SFinite.bind_assoc, eq]
      refine SFinite.bind_congr rfl fun x => ?_
      change k₁ x = SFinite.bind (Safe.Meaning.meaning (.lift _) (Safe.lift retSafe) (x, store, e₂)) k₂
      rw [Sound.lift_embed _ (Safe.lift retSafe) retSafe (x, store, e₂),
        Safe.Rules.ret_everywhere_of _ retSafe
          (Safe.pair (Safe.var .head) (Safe.var (.tail .head))) (x, store, e₂),
        Space.Laws.embed_unit, SFinite.pure_bind,
        Safe.Rules.pair_apply _ _ _ (Safe.var .head) (Safe.var (.tail .head)),
        Safe.Values.var_apply, Safe.Values.var_apply]
      exact agree x x store (m.refl x)

theorem bind {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {leftGrade rightGrade : Grade}
    {a b : Ty} {mA : Mask a} {mB : Mask b}
    {first₁ : Code Γ leftGrade a} {rest₁ : Code (a :: Γ) rightGrade b}
    {first₂ : Code (S :: Δ) leftGrade (.product a S)}
    {rest₂ : Code (S :: a :: Δ) rightGrade (.product b S)}
    (hf : CodeSim S em mA first₁ first₂)
    (hr : CodeSim S (em.keep mA) mB rest₁ rest₂) :
    CodeSim S em mB (.bind first₁ rest₁) (seq first₂ rest₂) := by
  obtain ⟨sf₁, sf₂, rf⟩ := hf
  obtain ⟨sr₁, sr₂, rr⟩ := hr
  have outRestSafe : Safe (rest₂.subst unpair) Measure.Set.univ :=
    Safe.subst rest₂ _ Sound.unpair_safe sr₂
  have seqSafe : Safe (seq first₂ rest₂) Measure.Set.univ := Safe.bind sf₂ outRestSafe
  refine ⟨Safe.bind sf₁ sr₁, seqSafe, fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  have bind₁ := Safe.Meaning.bind_embed_everywhere first₁ rest₁ (Safe.bind sf₁ sr₁) sf₁ sr₁ e₁
  have bind₂ := Safe.Meaning.bind_embed_everywhere first₂ (rest₂.subst unpair) seqSafe sf₂ outRestSafe (store, e₂)
  refine (congrArg (fun law => SFinite.bind law k₁) bind₁).trans
    ((?_ : _ = _).trans (congrArg (fun law => SFinite.bind law k₂) bind₂).symm)
  rw [SFinite.bind_assoc, SFinite.bind_assoc]
  refine rf e₁ e₂ rel store
    (Hom.comp (SFinite.extend k₁) (Hom.comp (Space.Monad.Laws.embed rightGrade _)
      (Hom.comp (Safe.Meaning.meaning rest₁ sr₁)
        (Space.pair (Hom.identity _) (Hom.constant _ _ e₁)))))
    (Hom.comp (SFinite.extend k₂) (Hom.comp (Space.Monad.Laws.embed rightGrade _)
      (Hom.comp (Safe.Meaning.meaning (rest₂.subst unpair) outRestSafe)
        (Space.pair (Hom.identity _) (Hom.constant _ _ (store, e₂))))))
    fun x₁ x₂ store' rx => ?_
  change SFinite.bind (Space.Monad.Laws.embed rightGrade (Space.Types.space b)
      (Safe.Meaning.meaning rest₁ sr₁ (x₁, e₁))) k₁ =
    SFinite.bind (Space.Monad.Laws.embed rightGrade (Space.Types.space (.product b S))
      (Safe.Meaning.meaning (rest₂.subst unpair) outRestSafe ((x₂, store'), store, e₂))) k₂
  rw [Safe.Meaning.subst_at rest₂ sr₂ unpair Sound.unpair_safe outRestSafe
      ((x₂, store'), store, e₂) (store', x₂, e₂) (Sound.unpair_at x₂ store' store e₂)]
  exact rr (x₁, e₁) (x₂, e₂) ⟨rx, rel⟩ store' k₁ k₂ agree

/-- Floated probability-graded right bind (such as a table fetch floated out of
a pure value by `bindFirst`/`float`): since `first₂` has probability mass one
and `rest₂` simulates `c₁` ignoring the fetched binder, sequencing `first₂` into
`rest₂` preserves continuation mass identically. -/
theorem bindRightProb {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {rightGrade : Grade}
    {a b : Ty} {mB : Mask b}
    {c₁ : Code Γ rightGrade b}
    {first₂ : Code (S :: Δ) .prob (.product a S)}
    {rest₂ : Code (S :: a :: Δ) rightGrade (.product b S)}
    (sf₂ : Safe first₂ Measure.Set.univ)
    (hr : CodeSim S (em.skipRight a) mB c₁ rest₂) :
    CodeSim S em mB c₁ (seq first₂ rest₂) := by
  obtain ⟨sc₁, sr₂, rr⟩ := hr
  have outRestSafe : Safe (rest₂.subst unpair) Measure.Set.univ :=
    Safe.subst rest₂ _ Sound.unpair_safe sr₂
  have seqSafe : Safe (seq first₂ rest₂) Measure.Set.univ := Safe.bind sf₂ outRestSafe
  refine ⟨sc₁, seqSafe, fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  have bind₂ := Safe.Meaning.bind_embed_everywhere first₂ (rest₂.subst unpair) seqSafe sf₂ outRestSafe (store, e₂)
  refine (?_ : _ = _).trans (congrArg (fun law => SFinite.bind law k₂) bind₂).symm
  rw [SFinite.bind_assoc]
  have prob : Measure.Measure.IsProbability
      (Space.Monad.Laws.embed .prob (Space.Types.space (.product a S))
        (Safe.Meaning.meaning first₂ sf₂ (store, e₂))).val :=
    SFinite.ofProbability_probability _
  have constRest :
      Hom.comp (SFinite.extend k₂) (Hom.comp (Space.Monad.Laws.embed rightGrade _)
        (Hom.comp (Safe.Meaning.meaning (rest₂.subst unpair) outRestSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (store, e₂))))) =
      Hom.constant _ _ (SFinite.bind (Space.Monad.Laws.embed rightGrade (Space.Types.space b)
        (Safe.Meaning.meaning c₁ sc₁ e₁)) k₁) := by
    apply Hom.ext
    intro p
    change SFinite.bind (Space.Monad.Laws.embed rightGrade (Space.Types.space (.product b S))
      (Safe.Meaning.meaning (rest₂.subst unpair) outRestSafe (p, store, e₂))) k₂ = _
    rw [Safe.Meaning.subst_at rest₂ sr₂ unpair Sound.unpair_safe outRestSafe
        (p, store, e₂) (p.2, p.1, e₂) (Sound.unpair_at p.1 p.2 store e₂)]
    exact (rr e₁ (p.1, e₂) rel p.2 k₁ k₂ agree).symm
  rw [constRest, SFinite.bind_probability_const _ prob]

/-- Left-hand `CodeSim` when the source is `c₁` at `.sfin` and the target
sequences a lifted probability-graded computation `first₂` into `rest₂`. -/
theorem bindRightProbLift {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ}
    {a b : Ty} {mB : Mask b}
    {c₁ : Code Γ .sfin b}
    {first₂ : Code (S :: Δ) .prob (.product a S)}
    {rest₂ : Code (S :: a :: Δ) .sfin (.product b S)}
    (sf₂ : Safe first₂ Measure.Set.univ)
    (hr : CodeSim S (em.skipRight a) mB c₁ rest₂) :
    CodeSim S em mB c₁ (seq (.lift first₂) rest₂) := by
  obtain ⟨sc₁, sr₂, rr⟩ := hr
  have outRestSafe : Safe (rest₂.subst unpair) Measure.Set.univ :=
    Safe.subst rest₂ _ Sound.unpair_safe sr₂
  have seqSafe : Safe (seq (.lift first₂) rest₂) Measure.Set.univ := Safe.bind (Safe.lift sf₂) outRestSafe
  refine ⟨sc₁, seqSafe, fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  have bind₂ := Safe.Meaning.bind_embed_everywhere (.lift first₂) (rest₂.subst unpair) seqSafe
    (Safe.lift sf₂) outRestSafe (store, e₂)
  refine (?_ : _ = _).trans (congrArg (fun law => SFinite.bind law k₂) bind₂).symm
  rw [SFinite.bind_assoc]
  have liftedEq :
      Space.Monad.Laws.embed .sfin (Space.Types.space (.product a S))
        (Safe.Meaning.meaning (.lift first₂) (Safe.lift sf₂) (store, e₂)) =
      Space.Monad.Laws.embed .prob (Space.Types.space (.product a S))
        (Safe.Meaning.meaning first₂ sf₂ (store, e₂)) :=
    Sound.lift_embed first₂ (Safe.lift sf₂) sf₂ (store, e₂)
  rw [liftedEq]
  have prob : Measure.Measure.IsProbability
      (Space.Monad.Laws.embed .prob (Space.Types.space (.product a S))
        (Safe.Meaning.meaning first₂ sf₂ (store, e₂))).val :=
    SFinite.ofProbability_probability _
  have constRest :
      Hom.comp (SFinite.extend k₂) (Hom.comp (Space.Monad.Laws.embed .sfin _)
        (Hom.comp (Safe.Meaning.meaning (rest₂.subst unpair) outRestSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (store, e₂))))) =
      Hom.constant _ _ (SFinite.bind (Space.Monad.Laws.embed .sfin (Space.Types.space b)
        (Safe.Meaning.meaning c₁ sc₁ e₁)) k₁) := by
    apply Hom.ext
    intro p
    change SFinite.bind (Space.Monad.Laws.embed .sfin (Space.Types.space (.product b S))
      (Safe.Meaning.meaning (rest₂.subst unpair) outRestSafe (p, store, e₂))) k₂ = _
    rw [Safe.Meaning.subst_at rest₂ sr₂ unpair Sound.unpair_safe outRestSafe
        (p, store, e₂) (p.2, p.1, e₂) (Sound.unpair_at p.1 p.2 store e₂)]
    exact (rr e₁ (p.1, e₂) rel p.2 k₁ k₂ agree).symm
  rw [constRest, SFinite.bind_probability_const _ prob]

theorem sumCases {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {grade : Grade}
    {a b ty : Ty} {mA : Mask a} {mB : Mask b} {m : Mask ty}
    {s₁ : Val Γ (.sum a b)} {s₂ : Val Δ (.sum a b)}
    {l₁ : Code (a :: Γ) grade ty} {l₂ : Code (S :: a :: Δ) grade (.product ty S)}
    {r₁ : Code (b :: Γ) grade ty} {r₂ : Code (S :: b :: Δ) grade (.product ty S)}
    (hs : ValSim em (.sum mA mB) s₁ s₂)
    (hl : CodeSim S (em.keep mA) m l₁ l₂)
    (hr : CodeSim S (em.keep mB) m r₁ r₂) :
    CodeSim S em m (.sumCases s₁ l₁ r₁)
      (.sumCases (s₂.weaken S) (l₂.rename swapTop) (r₂.rename swapTop)) := by
  obtain ⟨ss₁, ss₂, rs⟩ := hs
  obtain ⟨sl₁, sl₂, rl⟩ := hl
  obtain ⟨sr₁, sr₂, rr⟩ := hr
  have weakS : Safe (s₂.weaken S) Measure.Set.univ := Safe.rename _ _ ss₂
  have outSafe : Safe (.sumCases (s₂.weaken S) (l₂.rename swapTop) (r₂.rename swapTop)) Measure.Set.univ :=
    Safe.sumCases weakS
      (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ sl₂))
      (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ sr₂))
  refine ⟨Safe.sumCases ss₁ (Safe.safe_restrict _ (fun _ _ => trivial) sl₁)
      (Safe.safe_restrict _ (fun _ _ => trivial) sr₁), outSafe,
    fun e₁ e₂ rel store k₁ k₂ agree => ?_⟩
  rw [Safe.Meaning.sumCases_everywhere s₁ l₁ r₁ _ ss₁ sl₁ sr₁ e₁,
    Safe.Meaning.sumCases_everywhere (s₂.weaken S) (l₂.rename swapTop) (r₂.rename swapTop)
      outSafe weakS (Safe.rename _ _ sl₂) (Safe.rename _ _ sr₂) (store, e₂),
    Space.Operations.sumCases_apply, Space.Operations.sumCases_apply,
    Safe.Meaning.weaken s₂ ss₂ weakS]
  have r := rs e₁ e₂ rel
  cases h₁ : Safe.Meaning.meaning s₁ ss₁ e₁ <;> cases h₂ : Safe.Meaning.meaning s₂ ss₂ e₂ <;>
    simp only [h₁, h₂, Mask.Rel] at r
  · dsimp only
    rw [Safe.Meaning.rename_at l₂ sl₂ swapTop (Safe.rename _ _ sl₂) (_, store, e₂) (store, _, e₂)
        (fun v => by cases v with | head => rfl | tail w => cases w <;> rfl)]
    exact rl (_, e₁) (_, e₂) ⟨r, rel⟩ store k₁ k₂ agree
  · dsimp only
    rw [Safe.Meaning.rename_at r₂ sr₂ swapTop (Safe.rename _ _ sr₂) (_, store, e₂) (store, _, e₂)
        (fun v => by cases v with | head => rfl | tail w => cases w <;> rfl)]
    exact rr (_, e₁) (_, e₂) ⟨r, rel⟩ store k₁ k₂ agree

theorem of_eq {S : Ty} {Γ Δ : Ctx} {em : EnvMask Γ Δ} {grade : Grade} {ty : Ty} {m : Mask ty}
    {c₁ c₁' : Code Γ grade ty} {c₂ c₂' : Code (S :: Δ) grade (.product ty S)}
    (e₁ : c₁ = c₁') (e₂ : c₂ = c₂') (h : CodeSim S em m c₁' c₂') :
    CodeSim S em m c₁ c₂ :=
  e₁ ▸ e₂ ▸ h

/-- Main mass-preservation theorem for translated promoted state loops:
if `Code.promote (Code.stateFix init₁ step₁)` is safe everywhere, `em` is
surjective on target environments, `init₁` and `init₂` are related by
`stateMask`, and `step₁` and `step₂` preserve continuation mass modulo
`stateMask` and `.any`, then the store-passing promoted loop
`Code.promote (Code.stateFix (.pair (init₂.weaken S) (.var .head)) (outcome step₂))`
is safe everywhere (`Measure.Set.univ`) with zero `normalizeTotal`. -/
@[trust_claim] theorem stateFix_promote_safe
    {S : Ty} {Γ Δ : Ctx} (em : EnvMask Γ Δ) (surj : em.Surj)
    {state ty : Ty} (stateMask : Mask state)
    {init₁ : Val Γ state} {init₂ : Val Δ state}
    {step₁ : Code (state :: Γ) .sfin (.sum state ty)}
    {step₂ : Code (S :: state :: Δ) .sfin (.product (.sum state ty) S)}
    (srcPromSafe : Safe (Code.promote (Code.stateFix init₁ step₁)) Measure.Set.univ)
    (initSim : ValSim em stateMask init₁ init₂)
    (stepSim : CodeSim S (em.keep stateMask) (.sum stateMask .any) step₁ step₂) :
    Safe (Code.promote (Code.stateFix (.pair (init₂.weaken S) (.var .head)) (outcome step₂)))
      Measure.Set.univ := by
  obtain ⟨si₁, si₂, ri⟩ := initSim
  obtain ⟨ss₁, ss₂, rs⟩ := stepSim
  have srcLoopSafe : Safe (Code.stateFix init₁ step₁) Measure.Set.univ :=
    Safe.promote_body srcPromSafe
  have initWeakSafe : Safe (init₂.weaken S) Measure.Set.univ := Safe.rename _ _ si₂
  have initOutSafe : Safe (Val.pair (init₂.weaken S) (.var .head)) Measure.Set.univ :=
    Safe.pair initWeakSafe (Safe.var _)
  have stepOutSafe : Safe (outcome step₂) Measure.Set.univ := Sound.outcome_safe ss₂
  have tgtLoopSafe : Safe (Code.stateFix (.pair (init₂.weaken S) (.var .head)) (outcome step₂))
      Measure.Set.univ := by
    have stepOn : Safe (outcome step₂) (Safe.Invariant.anyState (.product state S) Measure.Set.univ) :=
      Safe.safe_restrict _ (fun _ _ => trivial) stepOutSafe
    exact Fix.StateLoop.stateFix_safe _ _ initOutSafe (Safe.Invariant.anyState _ Measure.Set.univ)
      Safe.Invariant.anyState_measurable (fun _ => trivial) stepOn (Safe.Invariant.anyState_stays stepOn)
  refine Safe.promote tgtLoopSafe fun point => ?_
  obtain ⟨store0, e₂⟩ := point
  obtain ⟨e₁, relEnv⟩ := surj e₂
  have srcAt := Fix.StateLoop.stateFix_get_of_safe init₁ step₁ srcLoopSafe si₁ ss₁ ⟨e₁, trivial⟩
  have tgtAt := Fix.StateLoop.stateFix_get_of_safe (.pair (init₂.weaken S) (.var .head))
    (outcome step₂) tgtLoopSafe initOutSafe stepOutSafe ⟨(store0, e₂), trivial⟩
  rw [← Safe.Meaning.meaning_apply, ← Safe.Meaning.meaning_apply] at srcAt
  rw [← Safe.Meaning.meaning_apply, ← Safe.Meaning.meaning_apply] at tgtAt
  let stepFamily₁ : SFinite.FamilyHom (Space.Types.space state) (Space.Types.space (.sum state ty)) :=
    Hom.comp (Hom.comp (Space.Monad.Laws.embed .sfin _) (Safe.Meaning.meaning step₁ ss₁))
      (Space.pair (Hom.identity _) (Hom.constant _ _ e₁))
  let stepFamily₂ : SFinite.FamilyHom (Space.Types.space (.product state S))
      (Space.Types.space (.sum (.product state S) (.product ty S))) :=
    Hom.comp (Hom.comp (Space.Monad.Laws.embed .sfin _) (Safe.Meaning.meaning (outcome step₂) stepOutSafe))
      (Space.pair (Hom.identity _) (Hom.constant _ _ (store0, e₂)))
  let R : (Space.Types.space state).Carrier → (Space.Types.space (.product state S)).Carrier → Prop :=
    fun st₁ st₂ => stateMask.Rel st₁ st₂.1
  have stepCoupled : ∀ x₁ x₂, R x₁ x₂ →
      ∀ (k₁ : SFinite.FamilyHom (Space.Types.space (.sum state ty)) (Space.terminal SFinite.realSource))
        (k₂ : SFinite.FamilyHom (Space.Types.space (.sum (.product state S) (.product ty S)))
          (Space.terminal SFinite.realSource)),
        (∀ a b, R a b → k₁ (Sum.inl a) = k₂ (Sum.inl b)) →
        (∀ y₁ y₂, k₁ (Sum.inr y₁) = k₂ (Sum.inr y₂)) →
        SFinite.bind (stepFamily₁ x₁) k₁ = SFinite.bind (stepFamily₂ x₂) k₂ := by
    intro x₁ x₂ rx k₁ k₂ hInl hInr
    change SFinite.bind (Space.Monad.Laws.embed .sfin (Space.Types.space (.sum state ty))
        (Safe.Meaning.meaning step₁ ss₁ (x₁, e₁))) k₁ =
      SFinite.bind (Space.Monad.Laws.embed .sfin
          (Space.Types.space (.sum (.product state S) (.product ty S)))
        (Safe.Meaning.meaning (outcome step₂) stepOutSafe ((x₂.1, x₂.2), (store0, e₂)))) k₂
    rw [Sound.outcome_bind step₂ ss₂ stepOutSafe x₂.1 x₂.2 store0 e₂ k₂]
    refine rs (x₁, e₁) (x₂.1, e₂) ⟨rx, relEnv⟩ x₂.2 k₁ (Sound.distributeKernel k₂) ?_
    intro o₁ o₂ store' ro
    cases o₁ <;> cases o₂ <;> simp only [Mask.Rel] at ro
    · exact hInl _ (_, store') ro
    · exact hInr _ (_, store')
  have initRel : R (Safe.Meaning.meaning init₁ si₁ e₁)
      (Safe.Meaning.meaning (.pair (init₂.weaken S) (.var .head)) initOutSafe (store0, e₂)) := by
    rw [Safe.Rules.pair_apply (init₂.weaken S) (.var .head) initOutSafe initWeakSafe (Safe.var _),
      Safe.Meaning.weaken init₂ si₂ initWeakSafe]
    exact ri e₁ e₂ relEnv
  have massEq := stateLoop_mass_eq_of_related stepFamily₁ stepFamily₂ R stepCoupled initRel
  have srcProb : Measure.Measure.IsProbability
      (Safe.Meaning.meaning (Code.stateFix init₁ step₁) srcLoopSafe e₁).val := by
    rw [← Safe.Promote.promote_apply _ srcPromSafe srcLoopSafe e₁]
    exact SFinite.ofProbability_probability _
  constructor
  change SFinite.mass (Space.Types.space (.product ty S))
      (Safe.Meaning.meaning (Code.stateFix (.pair (init₂.weaken S) (.var .head)) (outcome step₂))
        tgtLoopSafe (store0, e₂)) = Real.ENNReal.one
  rw [tgtAt, ← massEq, ← srcAt]
  exact srcProb.univ_eq_one

end CodeSim

end RePPL.Ch.Meaning.Memo.Translate.Mass
