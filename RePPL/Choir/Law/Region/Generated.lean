module
public import RePPL.Ch.Surface.Derived.RetryWithin
public import RePPL.Ch.Surface.Derived.Fold
public import RePPL.Ch.Surface.Derived.WeightQuotient
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Choir.Law.Region.Fragment
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.FirstOrder.MemoCache RePPL.Ch.Meaning.FirstOrder.MemoProduct RePPL.Ch.Meaning.FirstOrder.ProductRead RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Cast RePPL.Ch.Meaning.Safe.Compare RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Safe.List RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Normalize RePPL.Ch.Meaning.Safe.Promote RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Safe.Relation RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Safe.Tactic RePPL.Ch.Meaning.Safe.TacticAttr RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Space.Atoms RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Space.Laws RePPL.Ch.Meaning.Space.Memo RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Relation RePPL.Ch.Meaning.Space.Renaming RePPL.Ch.Meaning.Space.Support RePPL.Ch.Meaning.Space.Tensor RePPL.Ch.Meaning.Space.Traversal RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Values RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Surface.Derived.Retry RePPL.Ch.Surface.Derived.RetryWithin RePPL.Ch.Meaning.Space.Comparison

/-- Generated masses construct no suspensions, and generated samplers remain
in the same fragment. This includes lanes visited only by zero-weight fallback. -/
def _root_.RePPL.Choir.Dialect.Region.BuiltSupported {context : Ctx} {result : Ty}
    (built : Dialect.Region.Built context result) : Prop :=
  Dialect.Region.suspends built.1 = false ∧ Dialect.Region.supported built.2 = true

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.argumentWeights_supported {context : Ctx}
    {shape : Shape} (arguments : Args context [.tensor shape (.real .nonneg)])
    (allowed : Dialect.Region.suspends arguments = false) :
    Dialect.Region.suspends (Dialect.Region.argumentWeights arguments) = false := by
  cases arguments with
  | argsCons weights rest => exact (Bool.or_eq_false_iff.mp allowed).1

private theorem _root_.RePPL.Choir.Dialect.Region.counted_suspends
    {context : Ctx} {count : Nat} [NeZero count] :
    Dialect.Region.suspends
        (RePPL.Distributions.Categorical.Code.counted (count := count) (context := context)) =
      false := rfl

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.code_supported {context : Ctx}
    {count : Nat} [NeZero count] (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsAllowed : Dialect.Region.suspends weights = false) :
    Dialect.Region.supported (RePPL.Distributions.Categorical.Code.code count weights) = true := by
  simp [RePPL.Distributions.Categorical.Code.code, RePPL.Distributions.Categorical.Code.decoder,
    RePPL.Distributions.Categorical.Code.effective, RePPL.Distributions.Categorical.Code.positiveTotal,
    RePPL.Distributions.Categorical.Code.start,
    Uniform, Dialect.Region.supported, Dialect.Region.suspends, Dialect.Region.counted_suspends,
    weightsAllowed]

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.draw_supported {context : Ctx}
    (count : Nat) (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg)))
    (weightsAllowed : Dialect.Region.suspends weights = false) :
    Dialect.Region.supported (Dialect.Region.draw count nonzero weights) = true := by
  letI := nonzero
  simp [Dialect.Region.draw, Dialect.Region.supported, Dialect.Region.suspends, weightsAllowed]
  exact Dialect.Region.code_supported _ rfl

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.categorical_supported {context : Ctx}
    (count : Nat) (nonzero : NeZero count) (weights : Val context (.tensor [count] (.real .nonneg)))
    (density : Val (.index [count] :: context) (.real .nonneg))
    (weightsAllowed : Dialect.Region.suspends weights = false)
    (densityAllowed : Dialect.Region.suspends density = false) :
    Dialect.Region.BuiltSupported (Dialect.Region.categorical count nonzero weights density) := by
  simp [Dialect.Region.BuiltSupported, Dialect.Region.categorical, Code.weightQuotient,
    Dialect.Region.tilt, RePPL.Distributions.Categorical.Code.positiveTotal,
    RePPL.Distributions.Categorical.Code.effective, Dialect.Region.draw_supported, Dialect.Region.suspends,
    Dialect.Region.suspends_rename, weightsAllowed, densityAllowed]

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.superposition_supported {context : Ctx}
    {result : Ty} (count : Nat) (nonzero : NeZero count)
    (built : Dialect.Region.Built (.index [count] :: context) result)
    (allowed : Dialect.Region.BuiltSupported built) :
    Dialect.Region.BuiltSupported (Dialect.Region.superposition count nonzero built) := by
  rcases allowed with ⟨massAllowed, samplerAllowed⟩
  simp [Dialect.Region.BuiltSupported, Dialect.Region.superposition, Dialect.Region.supported,
    Dialect.Region.suspends, Dialect.Region.draw_supported, massAllowed, samplerAllowed]

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.product_supported {context : Ctx}
    {shape : Shape} {argument result : Ty} (values : Val context (.tensor shape argument))
    (outer : Val context (.real .nonneg))
    (built : Dialect.Region.Built (argument :: context) result)
    (valuesAllowed : Dialect.Region.suspends values = false)
    (outerAllowed : Dialect.Region.suspends outer = false)
    (allowed : Dialect.Region.BuiltSupported built) :
    Dialect.Region.BuiltSupported (Dialect.Region.product values outer built) := by
  have renamed : Dialect.Region.suspends
        (built.1.rename (Renaming.lift (Renaming.weaken (.index shape)))) = false :=
    (Dialect.Region.suspends_rename _ _).trans allowed.1
  have indexed : Dialect.Region.suspends
        (Phrase.tensorIndex (values.weaken (.index shape)) (Phrase.var .head)) = false := by
    simp [Dialect.Region.suspends, Phrase.weaken, Dialect.Region.suspends_rename, valuesAllowed]
  have instantiated := Dialect.Region.suspends_instantiate _ _ renamed indexed
  exact ⟨by
      simpa only [Dialect.Region.product, Dialect.Region.suspends, outerAllowed,
        Bool.false_or] using instantiated,
    by
      simpa only [Dialect.Region.product, Dialect.Region.supported, valuesAllowed, Bool.not_false,
        Bool.true_and] using allowed.2⟩

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.normalized_supported {context : Ctx}
    {result : Ty} (tilted untilted : Dialect.Region.Built context result)
    (tiltedAllowed : Dialect.Region.BuiltSupported tilted)
    (untiltedAllowed : Dialect.Region.BuiltSupported untilted) :
    Dialect.Region.BuiltSupported (Dialect.Region.normalized tilted untilted) := by
  rcases tiltedAllowed with ⟨tiltedMass, tiltedSampler⟩
  rcases untiltedAllowed with ⟨untiltedMass, _⟩
  simp [Dialect.Region.BuiltSupported, Dialect.Region.normalized, Code.weightQuotient,
    Dialect.Region.suspends,
    Dialect.Region.suspends_rename, tiltedMass, untiltedMass, tiltedSampler]

/-- Dropping a binder cannot introduce a suspension. The worker's separate
purity check is not used to infer safety from a bind's whole-program reading. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.ignored_supported {context : Ctx}
    {bound : Ty} {density : Val (bound :: context) (.real .nonneg)}
    {outer : Val context (.real .nonneg)} (allowed : Dialect.Region.suspends density = false)
    (found : Dialect.Region.ignored density = some outer) :
    Dialect.Region.suspends outer = false := by
  unfold Dialect.Region.ignored at found
  cases dropped : PartialRenaming.dropHead? density with
  | none => rw [dropped] at found; cases found
  | some candidate =>
      rw [dropped] at found
      change (if candidate.admitted then some candidate else none) = some outer at found
      split at found
      · cases found
        have weakened := PartialRenaming.weaken_of_dropHead? dropped
        rw [← weakened, Dialect.Region.suspends_rename] at allowed
        exact allowed
      · cases found

/-- The categorical view carries the original weights as a syntactic
subterm. Admission of the call therefore admits those weights independently. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.called_supported {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    (call : RePPL.Distributions.Categorical.Code.Call phrase)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg))
    (sourceAllowed : Dialect.Region.supported phrase = true)
    (densityAllowed : Dialect.Region.suspends density = false) :
    Dialect.Region.BuiltSupported (Dialect.Region.called call density) := by
  obtain ⟨count, nonzero, weights, rfl, same⟩ := call
  cases eq_of_heq same
  apply Dialect.Region.categorical_supported
  · change (!Dialect.Region.suspends weights && _) = true at sourceAllowed
    have head := ((Bool.and_eq_true _ _).mp sourceAllowed).1
    cases found : Dialect.Region.suspends weights <;> simp_all
  · exact densityAllowed

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.calledLifted_supported {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    (call : Dialect.Region.LiftedCall phrase)
    (density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg))
    (sourceAllowed : Dialect.Region.supported phrase = true)
    (densityAllowed : Dialect.Region.suspends density = false) :
    Dialect.Region.BuiltSupported (Dialect.Region.calledLifted call density) := by
  obtain ⟨count, nonzero, weights, rfl, original, same, coherent, weightsAllowed⟩ := call
  exact Dialect.Region.categorical_supported count nonzero weights density
    (weightsAllowed sourceAllowed) densityAllowed

end RePPL.Choir.Region
