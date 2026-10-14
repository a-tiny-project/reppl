import RePPL.Ch.HigherOrder.MemoProduct
import Problib.Measure.Memo.Pi
import Problib.Measure.Memo.Product
import Trust.Claim

set_option autoImplicit false

/-!
# The first-order reading of a memoizer

A memoizer's kernel at each environment is the product of its body's kernels at
the keys, with the original environment captured. At a `Bool` result that
product is Problib's Boolean memo kernel, so the sparse lazy reading and the
per-table masses hold of the memoizer's kernel. The body's reading is an
argument; nothing here reads the kernel semantics.
-/

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Problib

variable {Γ : Ctx} {e : Semantics.FirstOrderContext Γ}

/-- A memoizer's kernel is the product of its body's kernels at the keys. -/
@[trust_claim] theorem kernel_mem_isProduct {key τ : Ty} (keyEvidence : Key key)
    {result : Semantics.FirstOrder τ} {body : Code (key :: Γ) .prob τ}
    (i : FirstOrderInterpretation e (.memo keyEvidence result) (Code.mem keyEvidence body))
    (bodyMeaning : FirstOrderInterpretation
      (Semantics.FirstOrderContext.cons keyEvidence.countable.firstOrder e) result body)
    (ρ : Env Semantics.base Γ) :
    Measure.Pi.IsProduct (i.kernel ρ) fun value => bodyMeaning.kernel (value, ρ) := by
  rw [kernel_apply]
  have equal : interpret (Code.mem keyEvidence body) i.interpretable =
      memValue keyEvidence result (interpret body bodyMeaning.interpretable) :=
    interpret_mem_firstOrder keyEvidence body bodyMeaning.interpretable result
  rw [equal]
  exact (memValue_isProduct keyEvidence result (interpret body bodyMeaning.interpretable)
    (ofAtomicEnvironmentHom e ρ)).congr_laws fun value => (kernel_apply bodyMeaning (value, ρ)).symm

/-- Each key of a memoizer's table has the body's kernel at that key. -/
@[trust_claim] theorem kernel_mem_coordinate {key τ : Ty} (keyEvidence : Key key)
    {result : Semantics.FirstOrder τ} {body : Code (key :: Γ) .prob τ}
    (i : FirstOrderInterpretation e (.memo keyEvidence result) (Code.mem keyEvidence body))
    (bodyMeaning : FirstOrderInterpretation
      (Semantics.FirstOrderContext.cons keyEvidence.countable.firstOrder e) result body)
    (ρ : Env Semantics.base Γ) (value : key.denote Semantics.base) :
    (i.kernel ρ).map (fun table => table value)
        (Measure.Space.coordinate_measurable (fun _ : key.denote Semantics.base => result.space)
          value) =
      bodyMeaning.kernel (value, ρ) :=
  (kernel_mem_isProduct keyEvidence i bodyMeaning ρ).coordinate value

/-- At a `Bool` result a memoizer's kernel is the Boolean memo kernel of its
body. -/
@[trust_claim] theorem kernel_mem_bool {key : Ty} (keyEvidence : Key key)
    {body : Code (key :: Γ) .prob .bool}
    (i : FirstOrderInterpretation e (.memo keyEvidence .bool) (Code.mem keyEvidence body))
    (bodyMeaning : FirstOrderInterpretation
      (Semantics.FirstOrderContext.cons keyEvidence.countable.firstOrder e) .bool body) :
    i.kernel = Measure.Memo.Indexed.ofBody (keyEvidence.countable.enumeration Semantics.base).encode
      (keyEvidence.countable.enumeration Semantics.base).decode bodyMeaning.kernel :=
  Measure.Kernel.ext fun ρ => Measure.Pi.IsProduct.ext
    (kernel_mem_isProduct keyEvidence i bodyMeaning ρ)
    (Measure.Memo.Indexed.ofBody_isProduct _ _ (keyEvidence.countable.enumeration Semantics.base).decode_encode
      bodyMeaning.kernel bodyMeaning.kernel_isProbability ρ)

/-- At a `Bool` result a finite query of a memoizer's table has the mass of the
sparse lazy run of the body's per-key biases. -/
@[trust_claim] theorem kernel_mem_lazy {key : Ty} (keyEvidence : Key key)
    {body : Code (key :: Γ) .prob .bool}
    (i : FirstOrderInterpretation e (.memo keyEvidence .bool) (Code.mem keyEvidence body))
    (bodyMeaning : FirstOrderInterpretation
      (Semantics.FirstOrderContext.cons keyEvidence.countable.firstOrder e) .bool body)
    (ρ : Env Semantics.base Γ) {α : Type} (queries : Measure.Memo.Query α (key.denote Semantics.base))
    (event : Measure.Set α) :
    i.kernel ρ (Measure.Set.preimage queries.eval event) =
      Measure.Memo.Sparse.run (Measure.Memo.bodyBias bodyMeaning.kernel ρ) [] queries event := by
  rw [kernel_mem_bool keyEvidence i bodyMeaning, Measure.Memo.Indexed.ofBody_apply]
  exact Measure.Memo.Indexed.lazy_eq_table _ _ (keyEvidence.countable.enumeration Semantics.base).decode_encode
    _ _ _

/-- At a finite key a memoizer's kernel puts on one table the product, over the
keys, of the body's weight on that key's entry. -/
@[trust_claim] theorem kernel_mem_singleton {key : Ty} (finite : FiniteKey key)
    {body : Code (key :: Γ) .prob .bool}
    (i : FirstOrderInterpretation e (.memo finite.key .bool) (Code.mem finite.key body))
    (bodyMeaning : FirstOrderInterpretation
      (Semantics.FirstOrderContext.cons finite.key.countable.firstOrder e) .bool body)
    (ρ : Env Semantics.base Γ) (entries : key.denote Semantics.base → Bool) :
    i.kernel ρ (Measure.Set.singleton entries) =
      Measure.Pi.massProduct (finite.keys Semantics.base) fun value => Real.ENNReal.ofReal
        (Measure.Memo.Cell.weight (Measure.Memo.bodyBias bodyMeaning.kernel ρ value) (entries value)) := by
  have equal : Measure.Set.singleton entries =
      fun table => ∀ value ∈ finite.keys Semantics.base, table value = entries value := by
    apply Measure.Set.ext
    intro table
    exact ⟨fun same _ _ => same ▸ rfl,
      fun agree => funext fun value => agree value (finite.mem_keys Semantics.base value)⟩
  rw [equal, kernel_mem_bool finite.key i bodyMeaning, Measure.Memo.Indexed.ofBody_apply]
  exact Measure.Memo.Indexed.law_entries _ _ (finite.key.countable.enumeration Semantics.base).decode_encode
    _ entries (finite.keys_nodup Semantics.base)

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
