module

public import Init

set_option autoImplicit false

namespace Probability.Domain

public section

universe u v w

structure CPO (α : Type u) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  sup : (c : Nat → α) → (∀ i j, i ≤ j → le (c i) (c j)) → α
  below_sup : ∀ c hc n, le (c n) (sup c hc)
  sup_least : ∀ c hc b, (∀ n, le (c n) b) → le (sup c hc) b

namespace CPO

variable {α : Type u} {β : Type v} {γ : Type w}

abbrev Chain (D : CPO α) (c : Nat → α) : Prop := ∀ i j, i ≤ j → D.le (c i) (c j)

structure Continuous (D : CPO α) (E : CPO β) (f : α → β) : Prop where
  monotone : ∀ {x y}, D.le x y → E.le (f x) (f y)
  preserves : ∀ c hc, f (D.sup c hc) = E.sup (fun n => f (c n))
    (fun i j h => monotone (hc i j h))

theorem sup_const (D : CPO α) (a : α) :
    D.sup (fun _ => a) (fun _ _ _ => D.refl a) = a :=
  D.antisymm (D.sup_least _ _ _ (fun _ => D.refl a)) (D.below_sup (fun _ => a) _ 0)

theorem sup_mono (D : CPO α) {c d : Nat → α} {hc : D.Chain c} {hd : D.Chain d}
    (h : ∀ n, D.le (c n) (d n)) : D.le (D.sup c hc) (D.sup d hd) :=
  D.sup_least _ _ _ (fun n => D.trans (h n) (D.below_sup _ _ n))

/-- Suprema of equal chains are equal, whatever their chain proofs. -/
theorem sup_congr (D : CPO α) {first second : Nat → α} (firstChain : D.Chain first)
    (secondChain : D.Chain second) (equal : first = second) :
    D.sup first firstChain = D.sup second secondChain := by
  subst equal
  rfl

/-- A CPO is determined by its order: suprema are least upper bounds. -/
theorem eq_of_le {first second : CPO α} (same : first.le = second.le) : first = second := by
  obtain ⟨le, refl, trans, antisymm, sup, below_sup, sup_least⟩ := first
  obtain ⟨le', refl', trans', antisymm', sup', below_sup', sup_least'⟩ := second
  dsimp only at same
  subst same
  have equal : sup = sup' := funext fun chain => funext fun increasing =>
    antisymm (sup_least chain increasing _ (below_sup' chain increasing))
      (sup_least' chain increasing _ (below_sup chain increasing))
  subst equal
  rfl

theorem Continuous.identity (D : CPO α) : D.Continuous D (fun x => x) :=
  ⟨fun h => h, fun _ _ => rfl⟩

theorem Continuous.constant (D : CPO α) (E : CPO β) (b : β) :
    D.Continuous E (fun _ => b) := ⟨fun _ => E.refl b, fun _ _ => (E.sup_const b).symm⟩

theorem Continuous.comp {D : CPO α} {E : CPO β} {F : CPO γ}
    {f : α → β} {g : β → γ} (hg : E.Continuous F g) (hf : D.Continuous E f) :
    D.Continuous F (fun x => g (f x)) where
  monotone := fun h => hg.monotone (hf.monotone h)
  preserves := by
    intro c hc
    rw [hf.preserves, hg.preserves]

/-- A partial order whose increasing chains stabilize, at an index given as
data, is a CPO: a chain's supremum is its eventual value. -/
@[expose] def ofStable (le : α → α → Prop) (refl : ∀ a, le a a)
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (stable : ∀ chain : Nat → α, (∀ i j, i ≤ j → le (chain i) (chain j)) →
      {bound : Nat // ∀ n, bound ≤ n → chain n = chain bound}) : CPO α where
  le := le
  refl := refl
  trans := trans
  antisymm := antisymm
  sup := fun chain increasing => chain (stable chain increasing).val
  below_sup := fun chain increasing n => by
    by_cases below : n ≤ (stable chain increasing).val
    · exact increasing _ _ below
    · rw [(stable chain increasing).property n ((Nat.le_total _ _).resolve_left below)]
      exact refl _
  sup_least := fun _ _ _ upper => upper _

/-- Every monotone map out of a stable order is continuous. -/
theorem ofStable_continuous (le : α → α → Prop) (refl : ∀ a, le a a)
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (antisymm : ∀ {a b}, le a b → le b a → a = b)
    (stable : ∀ chain : Nat → α, (∀ i j, i ≤ j → le (chain i) (chain j)) →
      {bound : Nat // ∀ n, bound ≤ n → chain n = chain bound}) (E : CPO β) (f : α → β)
    (monotone : ∀ {a b}, le a b → E.le (f a) (f b)) :
    (ofStable le refl trans antisymm stable).Continuous E f where
  monotone := monotone
  preserves := fun chain increasing => by
    apply E.antisymm
    · exact E.below_sup (fun n => f (chain n)) _ (stable chain increasing).val
    · apply E.sup_least
      intro n
      exact monotone ((ofStable le refl trans antisymm stable).below_sup chain increasing n)

/-- The CPO on `α` read through a bijection with a CPO on `β`: `a ≤ a'` when
`encode a ≤ encode a'`, and a chain's supremum decodes the supremum of its
encoding. -/
@[expose] def ofInverse (encode : α → β) (decode : β → α)
    (decode_encode : ∀ a, decode (encode a) = a) (encode_decode : ∀ b, encode (decode b) = b)
    (D : CPO β) : CPO α where
  le := fun first second => D.le (encode first) (encode second)
  refl := fun _ => D.refl _
  trans := D.trans
  antisymm := fun {first second} below above => by
    rw [← decode_encode first, ← decode_encode second, D.antisymm below above]
  sup := fun chain increasing => decode (D.sup (fun n => encode (chain n)) increasing)
  below_sup := fun chain increasing n => by
    show D.le (encode (chain n)) (encode (decode (D.sup (fun n => encode (chain n)) increasing)))
    rw [encode_decode]
    exact D.below_sup (fun n => encode (chain n)) increasing n
  sup_least := fun chain increasing bound upper => by
    show D.le (encode (decode (D.sup (fun n => encode (chain n)) increasing))) (encode bound)
    rw [encode_decode]
    exact D.sup_least (fun n => encode (chain n)) increasing (encode bound) upper

/-- The discrete CPO: the stable order at equality, stabilizing at zero. -/
@[expose] def discrete (α : Type u) : CPO α :=
  ofStable Eq (fun _ => rfl) Eq.trans (fun same _ => same)
    (fun _ increasing => ⟨0, fun n _ => (increasing 0 n (Nat.zero_le n)).symm⟩)

/-- Every map out of a CPO whose order is equality is continuous: its increasing
chains are constant. -/
theorem continuous_from_equality (D : CPO α) (E : CPO β) (f : α → β)
    (equality : ∀ x y, D.le x y → x = y) : D.Continuous E f where
  monotone := fun below => by
    rw [equality _ _ below]
    exact E.refl _
  preserves := fun chain increasing => by
    have reached := equality _ _ (D.below_sup chain increasing 0)
    apply E.antisymm
    · rw [← reached]
      exact E.below_sup (fun n => f (chain n)) _ 0
    · apply E.sup_least
      intro n
      rw [(equality _ _ (increasing 0 n (Nat.zero_le n))).symm, reached]
      exact E.refl _

theorem continuous_from_discrete (E : CPO β) (f : α → β) :
    (discrete α).Continuous E f :=
  continuous_from_equality _ E f fun _ _ same => same

/-- A map into the discrete CPO is continuous exactly when it is constant on
comparable pairs. -/
theorem continuous_to_discrete_iff (D : CPO α) (f : α → β) :
    D.Continuous (discrete β) f ↔ ∀ x y, D.le x y → f x = f y := by
  constructor
  · intro continuous x y below
    exact continuous.monotone below
  · intro constant
    exact ⟨fun below => constant _ _ below, fun chain increasing =>
      (constant _ _ (D.below_sup chain increasing 0)).symm⟩

/-- Increasing chains in `Fin n` are eventually constant. -/
theorem finChain_stable {n : Nat} (chain : Nat → ULift.{u} (Fin n))
    (increasing : ∀ i j, i ≤ j → (chain i).down.val ≤ (chain j).down.val) :
    ∃ bound, ∀ m, bound ≤ m → chain m = chain bound := by
  refine Classical.byContradiction fun none => ?_
  have climb : ∀ height, ∃ index, height ≤ (chain index).down.val := by
    intro height
    induction height with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ height induction =>
        obtain ⟨index, low⟩ := induction
        obtain ⟨later, after, differ⟩ : ∃ later, index ≤ later ∧ chain later ≠ chain index :=
          Classical.byContradiction fun stays =>
            none ⟨index, fun later after => Classical.byContradiction fun differ =>
              stays ⟨later, after, differ⟩⟩
        refine ⟨later, ?_⟩
        have rises := increasing index later after
        have distinct : (chain later).down.val ≠ (chain index).down.val :=
          fun same => differ (congrArg ULift.up (Fin.ext same))
        omega
  obtain ⟨index, high⟩ := climb n
  have bounded := (chain index).down.isLt
  omega

/-- The order of the chain `0 < 1 < ⋯ < n - 1`. -/
@[expose] def FinLe {n : Nat} (a b : ULift.{u} (Fin n)) : Prop :=
  a.down.val ≤ b.down.val

theorem finLe_refl {n : Nat} (a : ULift.{u} (Fin n)) : FinLe a a :=
  Nat.le_refl _

theorem finLe_trans {n : Nat} {a b c : ULift.{u} (Fin n)} (below : FinLe a b)
    (above : FinLe b c) : FinLe a c :=
  Nat.le_trans below above

theorem finLe_antisymm {n : Nat} {a b : ULift.{u} (Fin n)} (below : FinLe a b)
    (above : FinLe b a) : a = b :=
  congrArg ULift.up (Fin.ext (Nat.le_antisymm below above))

/-- The stabilization index of an increasing chain in `Fin n`. -/
@[expose] noncomputable def finStable {n : Nat} (chain : Nat → ULift.{u} (Fin n))
    (increasing : ∀ i j, i ≤ j → FinLe (chain i) (chain j)) :
    {bound : Nat // ∀ m, bound ≤ m → chain m = chain bound} :=
  ⟨Classical.choose (finChain_stable chain increasing),
    Classical.choose_spec (finChain_stable chain increasing)⟩

/-- The chain `0 < 1 < ⋯ < n - 1` as a CPO. -/
@[expose] noncomputable def finOrder (n : Nat) : CPO (ULift.{u} (Fin n)) :=
  ofStable FinLe finLe_refl finLe_trans finLe_antisymm finStable

/-- Every monotone map out of a finite chain is continuous. -/
theorem finOrder_continuous {n : Nat} (E : CPO β) (f : ULift.{u} (Fin n) → β)
    (monotone : ∀ {a b : ULift.{u} (Fin n)}, FinLe a b → E.le (f a) (f b)) :
    (finOrder.{u} n).Continuous E f :=
  ofStable_continuous FinLe finLe_refl finLe_trans finLe_antisymm finStable E f monotone

@[expose] def product (D : CPO α) (E : CPO β) : CPO (α × β) where
  le := fun x y => D.le x.1 y.1 ∧ E.le x.2 y.2
  refl := fun x => ⟨D.refl x.1, E.refl x.2⟩
  trans := fun h k => ⟨D.trans h.1 k.1, E.trans h.2 k.2⟩
  antisymm := fun h k => Prod.ext (D.antisymm h.1 k.1) (E.antisymm h.2 k.2)
  sup := fun c hc => (D.sup (fun n => (c n).1) (fun i j h => (hc i j h).1),
    E.sup (fun n => (c n).2) (fun i j h => (hc i j h).2))
  below_sup := fun c _ n => ⟨D.below_sup (fun n => (c n).1) _ n, E.below_sup (fun n => (c n).2) _ n⟩
  sup_least := fun _ _ b h => ⟨D.sup_least _ _ b.1 (fun n => (h n).1),
    E.sup_least _ _ b.2 (fun n => (h n).2)⟩

@[expose] def pi {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i)) : CPO (∀ i, α i) where
  le := fun f g => ∀ i, (D i).le (f i) (g i)
  refl := fun f i => (D i).refl (f i)
  trans := fun h k i => (D i).trans (h i) (k i)
  antisymm := fun h k => funext (fun i => (D i).antisymm (h i) (k i))
  sup := fun c hc i => (D i).sup (fun n => c n i) (fun n m h => hc n m h i)
  below_sup := fun c _ n i => (D i).below_sup (fun n => c n i) _ n
  sup_least := fun _ _ _ h i => (D i).sup_least _ _ _ (fun n => h n i)

/-- The same-tag order: `⟨i, a⟩ ≤ ⟨j, b⟩` iff some `e : i = j` carries `a` below `b`. -/
@[expose] def SigmaLe {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i)) (x y : Σ i, α i) :
    Prop :=
  ∃ e : x.1 = y.1, (D y.1).le (cast (congrArg α e) x.2) y.2

theorem SigmaLe.tag {ι : Type v} {α : ι → Type u} {D : ∀ i, CPO (α i)} {x y : Σ i, α i}
    (h : SigmaLe D x y) : x.1 = y.1 :=
  match h with
  | ⟨e, _⟩ => e

/-- Two points over one tag compare as their payloads carried to that tag. -/
theorem sigmaLe_transport {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i))
    {x y : Σ i, α i} {i : ι} (ex : x.1 = i) (ey : y.1 = i) :
    SigmaLe D x y ↔ (D i).le (cast (congrArg α ex) x.2) (cast (congrArg α ey) y.2) := by
  obtain ⟨j, a⟩ := x
  obtain ⟨k, b⟩ := y
  simp only at ex ey
  subst ex
  subst ey
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- A chain element carried to the chain's stage-zero tag. -/
@[expose] def sigmaFibre {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i))
    (c : Nat → Σ i, α i) (hc : ∀ i j, i ≤ j → SigmaLe D (c i) (c j)) (n : Nat) :
    α (c 0).1 :=
  cast (congrArg α (hc 0 n (Nat.zero_le n)).tag.symm) (c n).2

theorem sigmaFibre_chain {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i))
    (c : Nat → Σ i, α i) (hc : ∀ i j, i ≤ j → SigmaLe D (c i) (c j)) :
    ∀ i j, i ≤ j → (D (c 0).1).le (sigmaFibre D c hc i) (sigmaFibre D c hc j) :=
  fun i j h => (sigmaLe_transport D (x := c i) (y := c j)
    (hc 0 i (Nat.zero_le i)).tag.symm (hc 0 j (Nat.zero_le j)).tag.symm).mp (hc i j h)

/-- The supremum of a same-tag chain: the fibre supremum at its stage-zero tag. -/
@[expose] def sigmaSup {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i))
    (c : Nat → Σ i, α i) (hc : ∀ i j, i ≤ j → SigmaLe D (c i) (c j)) : Σ i, α i :=
  ⟨(c 0).1, (D (c 0).1).sup (sigmaFibre D c hc) (sigmaFibre_chain D c hc)⟩

/-- The same-tag coproduct of CPOs over an arbitrary index type. A chain keeps
one tag, and its supremum is the fibre supremum at that tag. -/
@[expose] def sigma {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i)) : CPO (Σ i, α i) where
  le := SigmaLe D
  refl := fun x => ⟨rfl, (D x.1).refl x.2⟩
  trans := by
    intro x y z first second
    have ex : x.1 = z.1 := first.tag.trans second.tag
    exact (sigmaLe_transport D (x := x) (y := z) ex rfl).mpr ((D z.1).trans
      ((sigmaLe_transport D (x := x) (y := y) ex second.tag).mp first)
      ((sigmaLe_transport D (x := y) (y := z) second.tag rfl).mp second))
  antisymm := by
    intro x y first second
    obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    obtain ⟨e, h⟩ := first
    simp only at e
    subst e
    exact congrArg (Sigma.mk i) ((D i).antisymm h
      ((sigmaLe_transport D (x := ⟨i, b⟩) (y := ⟨i, a⟩) rfl rfl).mp second))
  sup := sigmaSup D
  below_sup := fun c hc n =>
    (sigmaLe_transport D (x := c n) (y := sigmaSup D c hc)
      (hc 0 n (Nat.zero_le n)).tag.symm rfl).mpr
      ((D (c 0).1).below_sup (sigmaFibre D c hc) (sigmaFibre_chain D c hc) n)
  sup_least := fun c hc b h =>
    (sigmaLe_transport D (x := sigmaSup D c hc) (y := b) rfl (h 0).tag.symm).mpr
      ((D (c 0).1).sup_least _ _ _ (fun n =>
        (sigmaLe_transport D (x := c n) (y := b)
          (hc 0 n (Nat.zero_le n)).tag.symm (h 0).tag.symm).mp (h n)))

theorem sigma_le_iff {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i)) (i j : ι)
    (a : α i) (b : α j) :
    (sigma D).le ⟨i, a⟩ ⟨j, b⟩ ↔ ∃ e : i = j, (D j).le (cast (congrArg α e) a) b :=
  Iff.rfl

theorem sigma_mk_le_mk {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i)) (i : ι)
    (a b : α i) : (sigma D).le ⟨i, a⟩ ⟨i, b⟩ ↔ (D i).le a b :=
  sigmaLe_transport D (x := ⟨i, a⟩) (y := ⟨i, b⟩) rfl rfl

/-- Every chain of the same-tag order has one tag. -/
theorem sigma_chain_tag {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i))
    (c : Nat → Σ i, α i) (hc : (sigma D).Chain c) (n : Nat) : (c n).1 = (c 0).1 :=
  (hc 0 n (Nat.zero_le n)).tag.symm

/-- Every chain of the same-tag order is a fibre chain at one tag. -/
theorem sigma_chain_eq {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i))
    (c : Nat → Σ i, α i) (hc : (sigma D).Chain c) :
    ∃ (i : ι) (f : Nat → α i), (D i).Chain f ∧ c = fun n => ⟨i, f n⟩ := by
  have recast : ∀ (point : Σ i, α i) (e : point.1 = (c 0).1),
      point = ⟨(c 0).1, cast (congrArg α e) point.2⟩ := by
    intro point e
    obtain ⟨j, a⟩ := point
    simp only at e
    subst e
    rfl
  exact ⟨(c 0).1, sigmaFibre D c hc, sigmaFibre_chain D c hc,
    funext fun n => recast (c n) (hc 0 n (Nat.zero_le n)).tag.symm⟩

/-- The supremum of a chain over the tag `j` is the fibre supremum at `j`. -/
theorem sigma_sup_eq {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i))
    (c : Nat → Σ i, α i) (hc : (sigma D).Chain c) (j : ι) (tag : ∀ n, (c n).1 = j)
    (fibre : (D j).Chain (fun n => cast (congrArg α (tag n)) (c n).2)) :
    (sigma D).sup c hc = ⟨j, (D j).sup _ fibre⟩ := by
  apply (sigma D).antisymm
  · apply (sigma D).sup_least
    intro n
    exact (sigmaLe_transport D (x := c n) (y := ⟨j, (D j).sup _ fibre⟩) (tag n) rfl).mpr
      ((D j).below_sup _ fibre n)
  · apply (sigmaLe_transport D (x := ⟨j, (D j).sup _ fibre⟩) (y := (sigma D).sup c hc)
      rfl (tag 0)).mpr
    apply (D j).sup_least
    intro n
    exact (sigmaLe_transport D (x := c n) (y := (sigma D).sup c hc) (tag n) (tag 0)).mp
      ((sigma D).below_sup c hc n)

/-- The supremum of a chain in one fibre is the fibre supremum. -/
theorem sigma_sup_mk {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i)) (i : ι)
    (c : Nat → α i) (hc : (D i).Chain c) (hs : (sigma D).Chain (fun n => ⟨i, c n⟩)) :
    (sigma D).sup (fun n => ⟨i, c n⟩) hs = ⟨i, (D i).sup c hc⟩ :=
  sigma_sup_eq D _ hs i (fun _ => rfl) hc

theorem continuous_sigmaMk {ι : Type v} {α : ι → Type u} (D : ∀ i, CPO (α i)) (i : ι) :
    (D i).Continuous (sigma D) (Sigma.mk i) where
  monotone := fun {a b} h => (sigma_mk_le_mk D i a b).mpr h
  preserves := fun c hc => (sigma_sup_mk D i c hc _).symm

/-- A fibrewise map of a same-tag sum is continuous when each fibre map is. -/
theorem continuous_sigmaMap {ι : Type v} {α : ι → Type u} {β : ι → Type w}
    (D : ∀ i, CPO (α i)) (E : ∀ i, CPO (β i)) (f : ∀ index, α index → β index)
    (continuous : ∀ index, (D index).Continuous (E index) (f index)) :
    (CPO.sigma D).Continuous (CPO.sigma E)
      (fun point => (⟨point.1, f point.1 point.2⟩ : Σ index, β index)) where
  monotone := by
    rintro ⟨index, first⟩ ⟨other, second⟩ ⟨same, below⟩
    simp only at same
    subst same
    exact ⟨rfl, (continuous index).monotone below⟩
  preserves := by
    intro chain increasing
    obtain ⟨index, values, valuesChain, rfl⟩ := CPO.sigma_chain_eq D chain increasing
    rw [CPO.sigma_sup_mk D index values valuesChain increasing,
      CPO.sigma_sup_mk E index (fun n => f index (values n))
        (fun i j le => (continuous index).monotone (valuesChain i j le)),
      (continuous index).preserves values valuesChain]

@[expose] def powerset (α : Type u) : CPO (α → Prop) where
  le := fun a b => ∀ x, a x → b x
  refl := fun _ _ h => h
  trans := fun h k x hx => k x (h x hx)
  antisymm := fun h k => funext (fun x => propext ⟨h x, k x⟩)
  sup := fun c _ x => ∃ n, c n x
  below_sup := fun _ _ n _ h => ⟨n, h⟩
  sup_least := fun _ _ _ h x ⟨n, hx⟩ => h n x hx

end CPO

end

end Probability.Domain
