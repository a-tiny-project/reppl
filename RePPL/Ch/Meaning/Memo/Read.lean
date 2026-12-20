module

public import RePPL.Ch.Meaning.FirstOrder.MemoProduct
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Values
public import Probability.Measure.Memo.Pi
public import Probability.Measure.Memo.Product
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The first-order reading of a memoizer, on global meanings

A memoizer's kernel at each environment is the product of its body's kernels at
the keys, with the original environment captured (`kernel_mem_isProduct`): the
memoizer's global meaning is the product memo law of its body's
(`mem_firstOrder`). At a `Bool` result that product is Probability's Boolean
memo kernel, so the sparse lazy reading and the per-table masses hold of the
memoizer's kernel. The body's interpretation is an argument.
-/

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Probability

variable {Γ : Syntax.Core.Ctx} {e : Carrier.Space.FirstOrderContext Γ}

/-- A memoizer's kernel is the product of its body's kernels at the keys. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_isProduct
    {key τ : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key) {result : Syntax.FirstOrder τ}
    {body : Syntax.Core.Code (key :: Γ) .prob τ}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.memo keyEvidence result)
      (Syntax.Core.Code.mem keyEvidence body))
    (bodyMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons keyEvidence.firstOrder e) result body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    Measure.Pi.IsProduct (i.kernel ρ) fun value => bodyMeaning.kernel (value, ρ) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply]
  have equal : Meaning.Safe.Meaning.meaning (Syntax.Core.Code.mem keyEvidence body) i.safe =
      Meaning.Space.Countable.memValue keyEvidence result
        (Meaning.Safe.Meaning.meaning body bodyMeaning.safe) :=
    Meaning.Safe.Values.mem_firstOrder keyEvidence body bodyMeaning.safe result
  rw [equal]
  exact (Meaning.Space.Countable.memValue_isProduct keyEvidence result
      (Meaning.Safe.Meaning.meaning body bodyMeaning.safe)
      (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e ρ)).congr_laws
    fun value =>
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply bodyMeaning (value, ρ)).symm

/-- Each key of a memoizer's table has the body's kernel at that key. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_coordinate
    {key τ : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key) {result : Syntax.FirstOrder τ}
    {body : Syntax.Core.Code (key :: Γ) .prob τ}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.memo keyEvidence result)
      (Syntax.Core.Code.mem keyEvidence body))
    (bodyMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons keyEvidence.firstOrder e) result body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) (value : key.denote Carrier.Base.base) :
    (i.kernel ρ).map (fun table => table value)
        (Measure.Space.coordinate_measurable (fun _ : key.denote Carrier.Base.base => result.space)
          value) = bodyMeaning.kernel (value, ρ) :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_isProduct keyEvidence i bodyMeaning
      ρ).coordinate
    value

/-- At a `Bool` result a memoizer's kernel is the Boolean memo kernel of its
body. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_bool
    {key : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    {body : Syntax.Core.Code (key :: Γ) .prob .bool}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.memo keyEvidence .bool)
      (Syntax.Core.Code.mem keyEvidence body))
    (bodyMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons keyEvidence.firstOrder e) .bool body) :
    i.kernel =
      Measure.Memo.Indexed.ofBody (keyEvidence.enumeration Carrier.Base.base).encode
        (keyEvidence.enumeration Carrier.Base.base).decode bodyMeaning.kernel :=
  Measure.Kernel.ext fun ρ =>
    Measure.Pi.IsProduct.ext
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_isProduct keyEvidence i
        bodyMeaning ρ)
      (Measure.Memo.Indexed.ofBody_isProduct _ _
        (keyEvidence.enumeration Carrier.Base.base).decode_encode bodyMeaning.kernel
        bodyMeaning.kernel_isProbability ρ)

/-- At a `Bool` result a finite query of a memoizer's table has the mass of the
sparse lazy run of the body's per-key biases. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_lazy
    {key : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    {body : Syntax.Core.Code (key :: Γ) .prob .bool}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.memo keyEvidence .bool)
      (Syntax.Core.Code.mem keyEvidence body))
    (bodyMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons keyEvidence.firstOrder e) .bool body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {α : Type}
    (queries : Measure.Memo.Query α (key.denote Carrier.Base.base)) (event : Measure.Set α) :
    i.kernel ρ (Measure.Set.preimage queries.eval event) =
      Measure.Memo.Sparse.run (Measure.Memo.bodyBias bodyMeaning.kernel ρ) [] queries event := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_bool keyEvidence i bodyMeaning,
    Measure.Memo.Indexed.ofBody_apply]
  exact Measure.Memo.Indexed.lazy_eq_table _ _
    (keyEvidence.enumeration Carrier.Base.base).decode_encode _ _ _

/-- At a finite key a memoizer's kernel puts on one table the product, over the
keys, of the body's weight on that key's entry. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_singleton
    {key : Syntax.Type.Ty} (finite : Surface.Derived.Memo.FiniteKey key)
    {body : Syntax.Core.Code (key :: Γ) .prob .bool}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.memo finite.key .bool)
      (Syntax.Core.Code.mem finite.key body))
    (bodyMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons finite.key.firstOrder e) .bool body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) (entries : key.denote Carrier.Base.base → Bool) :
    i.kernel ρ (Measure.Set.singleton entries) =
      Measure.Pi.massProduct (finite.keys Carrier.Base.base) fun value =>
        Real.ENNReal.ofReal (Measure.Memo.Cell.weight
          (Measure.Memo.bodyBias bodyMeaning.kernel ρ value) (entries value)) := by
  have equal : Measure.Set.singleton entries =
      fun table => ∀ value ∈ finite.keys Carrier.Base.base, table value = entries value := by
    apply Measure.Set.ext
    intro table
    exact ⟨fun same _ _ => same ▸ rfl,
      fun agree => funext fun value => agree value (finite.mem_keys Carrier.Base.base value)⟩
  rw [equal,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_bool finite.key i bodyMeaning,
    Measure.Memo.Indexed.ofBody_apply]
  exact Measure.Memo.Indexed.law_entries _ _
    (finite.key.enumeration Carrier.Base.base).decode_encode _ entries
    (finite.keys_nodup Carrier.Base.base)

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
