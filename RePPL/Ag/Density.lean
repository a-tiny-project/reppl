import RePPL.Ag.Finite
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag

open Problib.Probability Problib.Measure Problib.Real
open RePPL.Ch

/-- Function delivery on the real carrier: one pure Church lambda, available
for repeated application, whose real evaluation is the witness at every point. -/
@[implicit_reducible] def functionInterface (argument result : Ty) :
    Interface (argument.denote Ch.Semantics.base → result.denote Ch.Semantics.base) where
  Exhibit := { code : ⊢ argument → result // Ch.Pure code }
  realizes exhibit witness :=
    ∀ point, exhibit.val.eval Ch.Semantics.base exhibit.property () point = witness point

/-- The finite check of a first-order function follows from its real
realization: at an embedded point the witness is the embedding of the code's
term value, when the code makes no comparison. -/
@[trust_claim] theorem functionInterface.finite {argument result : Ty} (argumentType : Ch.Semantics.FirstOrder argument)
    (resultType : Ch.Semantics.FirstOrder result) {exhibit : Exh (functionInterface argument result)}
    {witness : argument.denote Ch.Semantics.base → result.denote Ch.Semantics.base}
    (realization : Realizes (functionInterface argument result) exhibit witness)
    (free : exhibit.val.comparisonFree = true) (point : argument.denote Finite.base) :
    witness (Finite.embed argumentType point) =
      Finite.embed resultType (exhibit.val.eval Finite.base exhibit.property () point) := by
  rw [← realization]
  exact (Finite.represents_iff_embed resultType _ _).mp
    (Finite.represents_trusted_of_comparisonFree exhibit.val exhibit.property free () () trivial
      point (Finite.Cert.trusted argument) (Finite.embed argumentType point)
      ((Finite.represents_iff_embed argumentType _ _).mpr rfl) (Finite.Cert.trusted result) rfl)

/-- Function delivery on the term evaluator's carrier: at every point the
code's value is the witness's term, whose real is exact. Native realization
may round it. -/
@[implicit_reducible] def finiteFunctionInterface (argument result : Ty) :
    Interface (argument.denote Finite.base → result.denote Finite.base) where
  Exhibit := { code : ⊢ argument → result // Ch.Pure code }
  realizes exhibit witness :=
    ∀ point, exhibit.val.eval Finite.base exhibit.property () point = witness point

/-! ### Densities over exact reals -/

/-- A density request names an exact reference table. Satisfaction is the
pointwise Radon–Nikodym identity: at every point of the result's space, the
kernel's mass is the reference's mass times the density. Both measures are
finite sums of point masses, so the identity determines the density on the
reference's support and leaves it free on reference-null points. -/
@[implicit_reducible, trust_claim] def densityRequest {result : Ty} (resultType : Semantics.FirstOrder result)
    (reference : Finite.Table (result.denote Finite.base)) :
    Request (Kernel (Space.discrete Unit) resultType.space) :=
  request (functionInterface result .nnreal) fun kernel density =>
    ∀ point, kernel () (Set.singleton point) =
      ENNReal.mul (Finite.embedTable resultType reference (Set.singleton point))
        (ENNReal.finite (density point))

/-- A density of a closed program against an exact reference table. -/
abbrev DensityAnswer {grade : Grade} {result : Ty} (source : Ch.Code [] grade result)
    (reference : Finite.Table (result.denote Finite.base))
    (resultType : Semantics.FirstOrder result := by first_order) :=
  Answer (churchLawSubject [] grade result)
    ((densityRequest resultType reference).pullback (closedView resultType)) source

/-- A delivered density at a value, as the term evaluator computes it from the
delivered code. -/
def DensityAnswer.valueAt {grade : Grade} {result : Ty} {source : Ch.Code [] grade result}
    {reference : Finite.Table (result.denote Finite.base)} {resultType : Semantics.FirstOrder result}
    (answer : DensityAnswer source reference resultType) (point : result.denote Finite.base) :
    Finite.Term :=
  (answer.exhibit.val.eval Finite.base answer.exhibit.property () point).val

/-- One support point of a density: the point, the density there, and code
that tests for the point and computes the density. -/
structure DensityEntry {result : Ty} (resultType : Semantics.FirstOrder result) where
  point : result.denote Finite.base
  density : Finite.NNTerm
  test : [result] ⊢ 𝔹
  value : [result] ⊢ ℝ≥0
  testPure : Ch.Pure test
  valuePure : Ch.Pure value
  test_iff : ∀ (pure : Ch.Pure test) input, test.eval Semantics.base pure (input, ()) = true ↔
    input = Finite.embed resultType point
  value_eval : ∀ (pure : Ch.Pure value) input,
    value.eval Semantics.base pure (input, ()) = density.denote

/-- A first-match lookup over the entries, and zero past them. -/
def lookupCode {result : Ty} {resultType : Semantics.FirstOrder result} :
    List (DensityEntry resultType) → ([result] ⊢ ℝ≥0)
  | [] => .nnrat 0
  | entry :: rest => .ite entry.test entry.value (lookupCode rest)

@[trust_claim] theorem lookupCode_pure {result : Ty} {resultType : Semantics.FirstOrder result} :
    (entries : List (DensityEntry resultType)) → Ch.Pure (lookupCode entries)
  | [] => rfl
  | entry :: rest => Bool.and_eq_true_iff.mpr ⟨entry.testPure,
      Bool.and_eq_true_iff.mpr ⟨entry.valuePure, lookupCode_pure rest⟩⟩

/-- At an entry's point, the lookup is the entry's density when the earlier
points are different reals. -/
@[trust_claim] theorem lookupCode_at {result : Ty} {resultType : Semantics.FirstOrder result} :
    (entries : List (DensityEntry resultType)) →
      entries.Pairwise (fun left right =>
        Finite.embed resultType left.point ≠ Finite.embed resultType right.point) →
      ∀ entry ∈ entries, ∀ pure : Ch.Pure (lookupCode entries),
        (lookupCode entries).eval Semantics.base pure
          (Finite.embed resultType entry.point, ()) = entry.density.denote
  | [], _, _, member, _ => nomatch member
  | head :: rest, distinct, entry, member, pure => by
      show (Phrase.ite head.test head.value (lookupCode rest)).eval Semantics.base pure _ = _
      simp only [Phrase.eval]
      rcases List.mem_cons.mp member with same | later
      · rw [show entry = head from same, (head.test_iff _ _).mpr rfl]
        exact head.value_eval _ _
      · have different : Finite.embed resultType entry.point ≠ Finite.embed resultType head.point :=
          fun equal => (List.pairwise_cons.mp distinct).1 entry later equal.symm
        rw [show ∀ testPure : Ch.Pure head.test, head.test.eval Semantics.base testPure
            (Finite.embed resultType entry.point, ()) = false from fun testPure => by
          cases tested : head.test.eval Semantics.base testPure
              (Finite.embed resultType entry.point, ())
          · rfl
          · exact absurd ((head.test_iff _ _).mp tested) different]
        exact lookupCode_at rest (List.pairwise_cons.mp distinct).2 entry later _

/-- Off every entry's point, the lookup is zero. -/
@[trust_claim] theorem lookupCode_outside {result : Ty} {resultType : Semantics.FirstOrder result} :
    (entries : List (DensityEntry resultType)) → (point : result.denote Semantics.base) →
      (∀ entry ∈ entries, point ≠ Finite.embed resultType entry.point) →
        ∀ pure : Ch.Pure (lookupCode entries),
          (lookupCode entries).eval Semantics.base pure (point, ()) = NNReal.zero
  | [], _, _, _ => NNReal.ofRat_zero
  | head :: rest, point, outside, pure => by
      show (Phrase.ite head.test head.value (lookupCode rest)).eval Semantics.base pure _ = _
      simp only [Phrase.eval]
      rw [show ∀ testPure : Ch.Pure head.test,
          head.test.eval Semantics.base testPure (point, ()) = false from fun testPure => by
        cases tested : head.test.eval Semantics.base testPure (point, ())
        · rfl
        · exact absurd ((head.test_iff _ _).mp tested) (outside head (List.mem_cons_self ..))]
      exact lookupCode_outside rest point (fun entry member =>
        outside entry (List.mem_cons_of_mem _ member)) _

/-- A checked density of a table against a reference: entries at different
reals, each satisfying the pointwise identity, and a table with no mass off
their points. -/
structure DensityTable {result : Ty} (resultType : Semantics.FirstOrder result)
    (table reference : Finite.Table (result.denote Finite.base)) where
  entries : List (DensityEntry resultType)
  total : result.total = true
  distinct : entries.Pairwise fun left right =>
    Finite.embed resultType left.point ≠ Finite.embed resultType right.point
  law : ∀ entry ∈ entries,
    Finite.embedTable resultType table (Set.singleton (Finite.embed resultType entry.point)) =
      ENNReal.mul
        (Finite.embedTable resultType reference
          (Set.singleton (Finite.embed resultType entry.point)))
        (ENNReal.finite entry.density.denote)
  outside : ∀ point, (∀ entry ∈ entries, point ≠ Finite.embed resultType entry.point) →
    Finite.embedTable resultType table (Set.singleton point) = ENNReal.zero

/-- The lookup lambda of a checked density. -/
@[trust_claim] def DensityTable.exhibit {result : Ty} {resultType : Semantics.FirstOrder result}
    {table reference : Finite.Table (result.denote Finite.base)}
    (densities : DensityTable resultType table reference) :
    Exh (functionInterface result .nnreal) :=
  ⟨.lam (lookupCode densities.entries),
    Bool.and_eq_true_iff.mpr ⟨densities.total, Bool.and_eq_true_iff.mpr
      ⟨rfl, lookupCode_pure densities.entries⟩⟩⟩

/-- A density answer from a table whose measure is the source's kernel, and a
checked density of it against the reference. The witness is the delivered
lambda's real meaning. -/
@[trust_claim] def tableDensity {grade : Grade} {result : Ty} (source : Ch.Code [] grade result)
    {resultType : Semantics.FirstOrder result} {table : Finite.Table (result.denote Finite.base)}
    (kernel : ∀ interpretation : Semantics.Interpretation Semantics.FirstOrderContext.nil
      resultType source, ⟦interpretation⟧ () = Finite.embedTable resultType table)
    (reference : Finite.Table (result.denote Finite.base))
    (densities : DensityTable resultType table reference)
    (interpreted : Nonempty (Semantics.Interpretation Semantics.FirstOrderContext.nil
      resultType source)) :
    DensityAnswer source reference resultType :=
  { exhibit := densities.exhibit
    ledger := .nil
    holds := interpreted.elim fun interpretation =>
      Continuous.law_holds_of interpretation ⟨
        fun point => (lookupCode densities.entries).eval Semantics.base
          (lookupCode_pure densities.entries) (point, ()), (by
          intro point
          show ⟦interpretation⟧ () (Set.singleton point) = _
          rw [kernel interpretation]
          show _ = ENNReal.mul _ (ENNReal.finite ((lookupCode densities.entries).eval
            Semantics.base (lookupCode_pure densities.entries) (point, ())))
          open Classical in
          by_cases found : ∃ entry ∈ densities.entries,
              point = Finite.embed resultType entry.point
          · obtain ⟨entry, member, equal⟩ := found
            subst equal
            rw [lookupCode_at densities.entries densities.distinct entry member]
            exact densities.law entry member
          · have outside : ∀ entry ∈ densities.entries,
                point ≠ Finite.embed resultType entry.point :=
              fun entry member equal => found ⟨entry, member, equal⟩
            rw [lookupCode_outside densities.entries point outside,
              densities.outside point outside]
            exact (ENNReal.mul_zero _).symm),
        fun _ => rfl⟩ }

/-- A density answer from a source's exact table and a checked density
against the reference. -/
@[trust_claim] def exactDensity {grade : Grade} {result : Ty} (source : Ch.Code [] grade result)
    {table : Finite.Table (result.denote Finite.base)} (out : Finite.Out source () table)
    {resultType : Semantics.FirstOrder result}
    (reference : Finite.Table (result.denote Finite.base))
    (densities : DensityTable resultType table reference)
    (interpreted : Nonempty (Semantics.Interpretation Semantics.FirstOrderContext.nil
      resultType source)) :
    DensityAnswer source reference resultType :=
  tableDensity source (fun interpretation => Finite.sound interpretation out) reference densities
    interpreted

/-- A ratio keeps a table whose measure is the reference program's kernel,
alongside the numerator's density against it. -/
structure FiniteDensityRatio {grade referenceGrade : Grade} {result : Ty}
    (source : Ch.Code [] grade result) (referenceSource : Ch.Code [] referenceGrade result)
    (resultType : Semantics.FirstOrder result := by first_order) where
  reference : Finite.Table (result.denote Finite.base)
  reference_kernel : ∀ interpretation : Semantics.Interpretation Semantics.FirstOrderContext.nil
    resultType referenceSource, ⟦interpretation⟧ () = Finite.embedTable resultType reference
  answer : DensityAnswer source reference resultType

end RePPL.Ag
