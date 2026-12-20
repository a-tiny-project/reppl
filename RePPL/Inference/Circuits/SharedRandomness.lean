module

public import RePPL.Inference.Circuits.Preserve
public import RePPL.Ch.Meaning.Safe.Conditional
public import RePPL.Ch.Meaning.Memo.Finite
public import RePPL.Ch.Meaning.Memo.Keys
public import RePPL.Ch.Meaning.Memo.Read
public import RePPL.Ch.Meaning.FirstOrder.MemoProduct
public import RePPL.Ch.Meaning.Fix.Generator
import RePPL.Ch.Surface
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Compositional exact circuit rules for memoized shared randomness (`mem` / `CoincidingKeys`)

Naive independent product factorization duplicates latent draws whenever two
lookups hit coinciding keys (`CoincidingKeys`), breaking both event
probabilities and unnormalized scored integrals (`naive_product_score_mismatch`).

This module provides compositional `CircuitPreservesAnswer`, `Mass`,
`Integral`, and `WeightedSampler` rules that compile `Code.mem` while
preserving exact unnormalized integrals for every input and admissible
continuation (`bind` / `score`):

- **Finite keys (`FiniteKey`)**: compiles `Code.bind (Code.mem finite.key body) cont`
  into the shared finite table draw `finite.draws body` read by `finite.read`
  (`circuitPreservesMemFinite`, `circuitPreservesMemFiniteTable`,
  `memFiniteTableMass`, `memFiniteTableObservableIntegral`, `memFiniteTableWeighted`).
- **Countable keys (`Key`, including `ℕ`) with dynamic `CoincidingKeys`**:
  compiles two lookups `f k₁`, `f k₂` under `f ← mem body` into a
  `keyEq`-branching circuit (`sharedTwoReadsCode`) that shares a single draw
  when keys coincide and draws independently when keys are distinct
  (`circuitPreservesMemTwoReads`, `memTwoReadsMass`,
  `memTwoReadsObservableIntegral`, `memTwoReadsWeighted`), plus static
  specializations for always-coinciding and always-distinct keys.
- **Adaptive Boolean query trees**: connects `Code.mem` to sparse lazy
  evaluation (`memBoolQuery_event_eq_sparse`). -/

set_option autoImplicit false

namespace RePPL.Inference.Circuits.SharedRandomness

open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Inference.Core.Law RePPL.Inference.Exact.Law RePPL.Inference.Exact.Law.Continuous.Law
open RePPL.Inference.Circuits.Preserve
open scoped Rat

section Control

/-- Lebesgue integration over the quasi-Borel Boolean space evaluates to the
weighted sum of the `false` and `true` atoms. -/
@[trust_claim] theorem lintegral_spaceBool (μ : Measure (space .bool).toMeasurable)
    (payoff : Bool → ENNReal) :
    Measure.lintegral μ payoff =
      ENNReal.add (ENNReal.mul (μ (Set.singleton false)) (payoff false))
        (ENNReal.mul (μ (Set.singleton true)) (payoff true)) := by
  have h := Ch.Meaning.Fix.Generator.bool_discrete
  generalize (space .bool).toMeasurable = sp at μ h
  subst h
  exact Measure.lintegral_bool μ payoff

/-- Safety of `Code.flip threshold` at any context and threshold. -/
@[trust_claim] theorem codeFlip_safe {context : Ctx}
    (threshold : Syntax.Type.Domain.RatIn .unitInterval) :
    Safe (Code.flip (context := context) threshold) Set.univ :=
  Safe.bind (Safe.prim .uniform Safe.argsNil)
    (Safe.ret (Safe.binary _ (Safe.var .head) (Safe.literal (.real .unitInterval) threshold)))

/-- Conditional code is safe everywhere whenever its condition and both branches
are safe everywhere. -/
@[trust_claim] theorem codeIte_safe {context : Ctx} {grade : Grade} {result : Ty}
    {condition : Val context .bool} {onTrue onFalse : Code context grade result}
    (condSafe : Safe condition Set.univ) (trueSafe : Safe onTrue Set.univ)
    (falseSafe : Safe onFalse Set.univ) :
    Safe (Code.ite condition onTrue onFalse) Set.univ :=
  Safe.Conditional.code condSafe trueSafe falseSafe

/-- Evaluating `Code.ite` selects the true branch when the condition evaluates
to `true`. -/
@[trust_claim] theorem codeIte_true {context : Ctx} {grade : Grade} {result : Ty}
    {condition : Val context .bool} {onTrue onFalse : Code context grade result}
    (condSafe : Safe condition Set.univ) (trueSafe : Safe onTrue Set.univ)
    (falseSafe : Safe onFalse Set.univ)
    (safe : Safe (Code.ite condition onTrue onFalse) Set.univ)
    (input : (environment context).Carrier)
    (isTrue : meaning condition condSafe input = true) :
    meaning (Code.ite condition onTrue onFalse) safe input =
      meaning onTrue trueSafe input :=
  (Safe.Conditional.code_apply condSafe trueSafe falseSafe input).trans (by rw [isTrue, Bool.cond_true])

/-- Evaluating `Code.ite` selects the false branch when the condition evaluates
to `false`. -/
@[trust_claim] theorem codeIte_false {context : Ctx} {grade : Grade} {result : Ty}
    {condition : Val context .bool} {onTrue onFalse : Code context grade result}
    (condSafe : Safe condition Set.univ) (trueSafe : Safe onTrue Set.univ)
    (falseSafe : Safe onFalse Set.univ)
    (safe : Safe (Code.ite condition onTrue onFalse) Set.univ)
    (input : (environment context).Carrier)
    (isFalse : meaning condition condSafe input = false) :
    meaning (Code.ite condition onTrue onFalse) safe input =
      meaning onFalse falseSafe input :=
  (Safe.Conditional.code_apply condSafe trueSafe falseSafe input).trans (by rw [isFalse, Bool.cond_false])

/-- Pointwise evaluation of `Code.ite` by branching on the condition's Boolean
value. -/
@[trust_claim] theorem codeIte_apply {context : Ctx} {grade : Grade} {result : Ty}
    {condition : Val context .bool} {onTrue onFalse : Code context grade result}
    (condSafe : Safe condition Set.univ) (trueSafe : Safe onTrue Set.univ)
    (falseSafe : Safe onFalse Set.univ)
    (safe : Safe (Code.ite condition onTrue onFalse) Set.univ)
    (input : (environment context).Carrier) :
    meaning (Code.ite condition onTrue onFalse) safe input =
      match meaning condition condSafe input with
      | true => meaning onTrue trueSafe input
      | false => meaning onFalse falseSafe input := by
  cases h : meaning condition condSafe input
  · exact codeIte_false condSafe trueSafe falseSafe safe input h
  · exact codeIte_true condSafe trueSafe falseSafe safe input h

end Control

section KeyRelations

/-- Two key expressions coincide at an encoded parameter `x` when their
semantic key values agree. -/
def CoincidingKeys {context : Ctx} {key : Ty} {X : QSpace}
    (encode : Hom X (environment context)) (first second : Val context key)
    (firstSafe : Safe first Set.univ) (secondSafe : Safe second Set.univ) (x : X.Carrier) : Prop :=
  meaning first firstSafe (encode x) = meaning second secondSafe (encode x)

/-- Two key expressions are distinct at an encoded parameter `x` when their
semantic key values differ. -/
def DistinctKeys {context : Ctx} {key : Ty} {X : QSpace}
    (encode : Hom X (environment context)) (first second : Val context key)
    (firstSafe : Safe first Set.univ) (secondSafe : Safe second Set.univ) (x : X.Carrier) : Prop :=
  meaning first firstSafe (encode x) ≠ meaning second secondSafe (encode x)

/-- `KeyCompare.keyEq` decides `CoincidingKeys` at every encoded parameter. -/
@[trust_claim] theorem keyEq_iff_coinciding {context : Ctx} {key : Ty} {X : QSpace}
    (keyEvidence : Key key) (encode : Hom X (environment context))
    (first second : Val context key)
    (firstSafe : Safe first Set.univ) (secondSafe : Safe second Set.univ) (x : X.Carrier) :
    meaning (Syntax.KeyCompare.keyEq keyEvidence first second)
        (Ch.Meaning.Memo.Keys.keyEq_safe keyEvidence firstSafe secondSafe) (encode x) = true ↔
      CoincidingKeys encode first second firstSafe secondSafe x :=
  Ch.Meaning.Memo.Keys.meaning_keyEq keyEvidence firstSafe secondSafe (encode x)

end KeyRelations

section FiniteMemo

variable {context : Ctx} {key τ result : Ty} {grade : Grade} {X : QSpace}
  {encode : Hom X (environment context)}

/-- Finite-key memoization preserves exact unnormalized laws when compiled into
its explicit finite-table desugaring `finite.memo body`. -/
@[macro_inline, trust_claim] def circuitPreservesMemFinite
    (finite : Surface.Derived.Memo.FiniteKey key)
    (body : Code (key :: context) .prob τ)
    (cont : Code (.arrow key τ :: context) grade result)
    (bodySafe : Safe body Set.univ)
    (contSafe : Safe cont Set.univ) :
    CircuitPreservesAnswer encode (Grade.join .prob grade)
      (.bind (.mem finite.key body) cont) :=
  ofLawEq (.bind (finite.memo body) cont)
    (Safe.bind (Safe.mem_finite finite bodySafe) contSafe)
    (Safe.bind (Safe.finiteMemo finite bodySafe) contSafe)
    fun x => by
      rw [bind_embed_everywhere (finite.memo body) cont _ (Safe.finiteMemo finite bodySafe) contSafe,
        bind_embed_everywhere (.mem finite.key body) cont _ (Safe.mem_finite finite bodySafe) contSafe,
        Ch.Meaning.Memo.Finite.mem_finite_memo finite body bodySafe]

/-- Finite-key shared-table compilation: compiles `let f ← mem body; cont f`
into the first-order shared-table circuit `let tbl ← finite.draws body; tableCont tbl`,
eliminating higher-order `mem` while preserving exact unnormalized integrals for
every encoded input and admissible continuation (`bind` / `score`). -/
@[macro_inline, trust_claim] def circuitPreservesMemFiniteTable
    (finite : Surface.Derived.Memo.FiniteKey key)
    (body : Code (key :: context) .prob τ)
    (cont : Code (.arrow key τ :: context) grade result)
    (tableCont : Code (finite.table τ :: context) grade result)
    (bodySafe : Safe body Set.univ)
    (contSafe : Safe cont Set.univ)
    (tableContSafe : Safe tableCont Set.univ)
    (readsTable : ∀ x (table : (space (finite.table τ)).Carrier),
      Laws.embed grade (space result) (meaning tableCont tableContSafe (table, encode x)) =
        Laws.embed grade (space result)
          (meaning cont contSafe
            (Ch.Meaning.Space.Memo.finiteLookup (τ := τ) finite table, encode x))) :
    CircuitPreservesAnswer encode (Grade.join .prob grade)
      (.bind (.mem finite.key body) cont) :=
  ofLawEq (.bind (finite.draws body) tableCont)
    (Safe.bind (Safe.mem_finite finite bodySafe) contSafe)
    (Safe.bind (Safe.finiteDraws finite bodySafe) tableContSafe)
    fun x => by
      rw [bind_embed_everywhere (finite.draws body) tableCont _ (Safe.finiteDraws finite bodySafe)
          tableContSafe (encode x),
        bind_embed_everywhere (.mem finite.key body) cont _ (Safe.mem_finite finite bodySafe)
          contSafe (encode x),
        Safe.Values.mem_finite finite body bodySafe,
        Ch.Meaning.Memo.Finite.finiteDraws_apply finite body bodySafe]
      change SFinite.bind
          (SFinite.ofProbability (Ch.Meaning.Space.Memo.finiteDrawValue finite (meaning body bodySafe)
            (encode x))) _ =
        SFinite.bind
          (SFinite.ofProbability
            (Probability.map (Ch.Meaning.Space.Memo.finiteLookup (τ := τ) finite)
              (Ch.Meaning.Space.Memo.finiteDrawValue finite (meaning body bodySafe) (encode x)))) _
      rw [SFinite.ofProbability_map, SFinite.bind_map]
      apply congrArg (SFinite.bind _)
      apply Hom.ext
      intro table
      exact readsTable x table

/-- Compositional `IntegralAnswer` rule for finite-key `mem` via shared-table
compilation. -/
@[macro_inline, trust_claim] def memFiniteTableIntegral
    (finite : Surface.Derived.Memo.FiniteKey key)
    {body : Code (key :: context) .prob τ}
    {cont : Code (.arrow key τ :: context) grade result}
    (tableCont : Code (finite.table τ :: context) grade result)
    {integrand : (space result).Carrier → ENNReal}
    (bodySafe : Safe body Set.univ)
    (contSafe : Safe cont Set.univ)
    (tableContSafe : Safe tableCont Set.univ)
    (readsTable : ∀ x (table : (space (finite.table τ)).Carrier),
      Laws.embed grade (space result) (meaning tableCont tableContSafe (table, encode x)) =
        Laws.embed grade (space result)
          (meaning cont contSafe
            (Ch.Meaning.Space.Memo.finiteLookup (τ := τ) finite table, encode x)))
    (compiled : IntegralAnswer encode (.bind (finite.draws body) tableCont) integrand) :
    IntegralAnswer encode (.bind (.mem finite.key body) cont) integrand :=
  integralOfPreserves
    (circuitPreservesMemFiniteTable finite body cont tableCont bodySafe contSafe tableContSafe
      readsTable)
    compiled

/-- Compositional `MassAnswer` rule for finite-key `mem` via shared-table
compilation, usable directly with `request ... : Mass ... := by apply_rule ...`. -/
@[macro_inline, trust_claim] def memFiniteTableMass
    {α : Type} {sourceSpace : Measure.Space α} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (finite : Surface.Derived.Memo.FiniteKey key)
    {body : Code (key :: context) .prob τ}
    {cont : Code (.arrow key τ :: context) grade result}
    (tableCont : Code (finite.table τ :: context) grade result)
    (bodySafe : Safe body Set.univ)
    (contSafe : Safe cont Set.univ)
    (tableContSafe : Safe tableCont Set.univ)
    (readsTable : ∀ x (table : (space (finite.table τ)).Carrier),
      Laws.embed grade (space result)
          (meaning tableCont tableContSafe (table, Exact.Encoded.lawEncoding encoding.measurable x)) =
        Laws.embed grade (space result)
          (meaning cont contSafe
            (Ch.Meaning.Space.Memo.finiteLookup (τ := τ) finite table,
              Exact.Encoded.lawEncoding encoding.measurable x)))
    (compiled : Exact.Encoded.MassAnswer sourceSpace env
      (.bind (finite.draws body) tableCont) encoding) :
    Exact.Encoded.MassAnswer sourceSpace env (.bind (.mem finite.key body) cont) encoding :=
  memFiniteTableIntegral finite tableCont bodySafe contSafe tableContSafe readsTable compiled

/-- Compositional `ObservableIntegralAnswer` rule for finite-key `mem` via
shared-table compilation. -/
@[macro_inline, trust_claim] def memFiniteTableObservableIntegral
    {α : Type} {sourceSpace : Measure.Space α} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (finite : Surface.Derived.Memo.FiniteKey key)
    {body : Code (key :: context) .prob τ}
    {cont : Code (.arrow key τ :: context) grade result}
    (tableCont : Code (finite.table τ :: context) grade result)
    {observable : Val [result] (.real .nonneg)} {obsPure : Pure observable}
    (bodySafe : Safe body Set.univ)
    (contSafe : Safe cont Set.univ)
    (tableContSafe : Safe tableCont Set.univ)
    (readsTable : ∀ x (table : (space (finite.table τ)).Carrier),
      Laws.embed grade (space result)
          (meaning tableCont tableContSafe (table, Exact.Encoded.lawEncoding encoding.measurable x)) =
        Laws.embed grade (space result)
          (meaning cont contSafe
            (Ch.Meaning.Space.Memo.finiteLookup (τ := τ) finite table,
              Exact.Encoded.lawEncoding encoding.measurable x)))
    (compiled : Exact.Encoded.ObservableIntegralAnswer sourceSpace env
      (.bind (finite.draws body) tableCont) observable obsPure encoding) :
    Exact.Encoded.ObservableIntegralAnswer sourceSpace env
      (.bind (.mem finite.key body) cont) observable obsPure encoding :=
  memFiniteTableIntegral finite tableCont bodySafe contSafe tableContSafe readsTable compiled

/-- Compositional `WeightedSamplerAnswer` rule for finite-key `mem` via
shared-table compilation. -/
@[macro_inline, trust_claim] def memFiniteTableWeighted
    {α : Type} {sourceSpace : Measure.Space α} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (finite : Surface.Derived.Memo.FiniteKey key)
    {body : Code (key :: context) .prob τ}
    {cont : Code (.arrow key τ :: context) grade result}
    (tableCont : Code (finite.table τ :: context) grade result)
    (bodySafe : Safe body Set.univ)
    (contSafe : Safe cont Set.univ)
    (tableContSafe : Safe tableCont Set.univ)
    (readsTable : ∀ x (table : (space (finite.table τ)).Carrier),
      Laws.embed grade (space result)
          (meaning tableCont tableContSafe (table, Exact.Encoded.lawEncoding encoding.measurable x)) =
        Laws.embed grade (space result)
          (meaning cont contSafe
            (Ch.Meaning.Space.Memo.finiteLookup (τ := τ) finite table,
              Exact.Encoded.lawEncoding encoding.measurable x)))
    (compiled : Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env
      (.bind (finite.draws body) tableCont) encoding) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env
      (.bind (.mem finite.key body) cont) encoding :=
  encodedWeightedOfPreserves
    (circuitPreservesMemFiniteTable finite body cont tableCont bodySafe contSafe tableContSafe
      readsTable)
    compiled

end FiniteMemo

section CountableCoincidingKeys

/-- Source pattern querying a memoized stochastic function at two runtime keys
`firstKey`, `secondKey` and passing `(v₁, v₂)` to an arbitrary continuation
`cont` (with `v₂` at `.head` and `v₁` at `.tail .head`). -/
def memTwoReads {context : Ctx} {key τ result : Ty} {grade : Grade}
    (keyEvidence : Key key) (body : Code (key :: context) .prob τ)
    (firstKey secondKey : Val context key) (cont : Code (τ :: τ :: context) grade result) :
    Code context (Grade.join .prob (Grade.join .prob (Grade.join .prob grade))) result :=
  ch% do
    let cache ← mem keyEvidence fun key => body key
    let first := cache firstKey
    let second := cache secondKey
    cont first second

/-- Compiled single-draw branch used when `firstKey` and `secondKey` coincide:
draws once at `firstKey` and shares the draw across both continuation arguments. -/
def sharedSingleDrawCode {context : Ctx} {key τ result : Ty} {grade : Grade}
    (body : Code (key :: context) .prob τ) (firstKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result) :
    Code context (Grade.join .prob (Grade.join .prob grade)) result :=
  ch% do
    let first ← body firstKey
    let second := first
    cont first second

/-- Naive independent-product branch used when `firstKey` and `secondKey` are
distinct: draws independently at `firstKey` and `secondKey`. -/
def independentTwoDrawsCode {context : Ctx} {key τ result : Ty} {grade : Grade}
    (body : Code (key :: context) .prob τ) (firstKey secondKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result) :
    Code context (Grade.join .prob (Grade.join .prob grade)) result :=
  let secondDraw : Code context .prob τ := ch% body secondKey
  ch% do
    let first ← body firstKey
    let second ← secondDraw
    cont first second

/-- Shared-randomness circuit compiling `memTwoReads` for arbitrary countable
keys (`Key`, including `ℕ`) by dispatching dynamically on `KeyCompare.keyEq`:
shares one draw when keys coincide (`CoincidingKeys`) and draws independently
when keys are distinct (`DistinctKeys`). -/
def sharedTwoReadsCode {context : Ctx} {key τ result : Ty} {grade : Grade}
    (keyEvidence : Key key) (body : Code (key :: context) .prob τ)
    (firstKey secondKey : Val context key) (cont : Code (τ :: τ :: context) grade result) :
    Code context (Grade.join .prob (Grade.join .prob grade)) result :=
  let shared := sharedSingleDrawCode body firstKey cont
  let independent := independentTwoDrawsCode body firstKey secondKey cont
  ch% if Syntax.KeyCompare.keyEq keyEvidence firstKey secondKey then shared else independent

private theorem callAtKey_safe {context : Ctx} {key τ : Ty}
    {body : Code (key :: context) .prob τ} {arg : Val context key}
    (bodySafe : Safe body Set.univ) (argSafe : Safe arg Set.univ) :
    Safe (body.call (.cons arg .id)) Set.univ :=
  Safe.subst body (Assignment.cons arg .id).substitution
    (fun boundVar => by
      cases boundVar with
      | head => exact argSafe
      | tail v => exact Safe.var v)
    bodySafe

private theorem callAtKey_apply {context : Ctx} {key τ : Ty}
    (body : Code (key :: context) .prob τ) (arg : Val context key)
    (bodySafe : Safe body Set.univ) (argSafe : Safe arg Set.univ)
    (safe : Safe (body.call (.cons arg .id)) Set.univ)
    (input : (environment context).Carrier) :
    meaning (body.call (.cons arg .id)) safe input =
      meaning body bodySafe (meaning arg argSafe input, input) :=
  subst_at body bodySafe (Assignment.cons arg .id).substitution
    (fun boundVar => by
      cases boundVar with
      | head => exact argSafe
      | tail v => exact Safe.var v)
    safe input (meaning arg argSafe input, input)
    (fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail v => exact Safe.Values.var_apply v _ input)

/-- Safety of `memTwoReads` from safety of its components. -/
@[trust_claim] theorem memTwoReads_safe {context : Ctx} {key τ result : Ty} {grade : Grade}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    {body : Code (key :: context) .prob τ} {firstKey secondKey : Val context key}
    {cont : Code (τ :: τ :: context) grade result}
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ) :
    Safe (memTwoReads keyEvidence body firstKey secondKey cont) Set.univ :=
  Safe.bind (Safe.mem_firstOrder keyEvidence bodySafe resultType)
    (Safe.bind
      (Safe.ret (Safe.app (Safe.var .head) (Safe.rename firstKey _ firstSafe)))
      (Safe.bind
        (Safe.ret (Safe.app (Safe.var (.tail .head))
          (Safe.rename secondKey _ secondSafe)))
        (Safe.rename cont _ contSafe)))

/-- Safety of `sharedSingleDrawCode`. -/
@[trust_claim] theorem sharedSingleDrawCode_safe {context : Ctx} {key τ result : Ty}
    {grade : Grade} {body : Code (key :: context) .prob τ} {firstKey : Val context key}
    {cont : Code (τ :: τ :: context) grade result}
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (contSafe : Safe cont Set.univ) :
    Safe (sharedSingleDrawCode body firstKey cont) Set.univ :=
  Safe.bind (callAtKey_safe bodySafe firstSafe)
    (Safe.bind (Safe.ret (Safe.var .head)) contSafe)

/-- Safety of `independentTwoDrawsCode`. -/
@[trust_claim] theorem independentTwoDrawsCode_safe {context : Ctx} {key τ result : Ty}
    {grade : Grade} {body : Code (key :: context) .prob τ}
    {firstKey secondKey : Val context key}
    {cont : Code (τ :: τ :: context) grade result}
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ) :
    Safe (independentTwoDrawsCode body firstKey secondKey cont) Set.univ :=
  Safe.bind (callAtKey_safe bodySafe firstSafe)
    (Safe.bind (Safe.rename _ _ (callAtKey_safe bodySafe secondSafe)) contSafe)

/-- Safety of `sharedTwoReadsCode`. -/
@[trust_claim] theorem sharedTwoReadsCode_safe {context : Ctx} {key τ result : Ty}
    {grade : Grade} (keyEvidence : Key key) {body : Code (key :: context) .prob τ}
    {firstKey secondKey : Val context key}
    {cont : Code (τ :: τ :: context) grade result}
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ) :
    Safe (sharedTwoReadsCode keyEvidence body firstKey secondKey cont) Set.univ :=
  codeIte_safe
    (Ch.Meaning.Memo.Keys.keyEq_safe keyEvidence firstSafe secondSafe)
    (sharedSingleDrawCode_safe bodySafe firstSafe contSafe)
    (independentTwoDrawsCode_safe bodySafe firstSafe secondSafe contSafe)

private theorem lawMeasure_prob_injective {τ : Ty} (resultType : Syntax.FirstOrder τ)
    {first second : Probability.Law (space τ)}
    (equal : Ch.Meaning.FirstOrder.Values.lawMeasure .prob resultType first =
      Ch.Meaning.FirstOrder.Values.lawMeasure .prob resultType second) :
    first = second := by
  have giry : Probability.StandardBorel.toGiry resultType.standardBorel
        (Probability.map (Ch.Meaning.Space.Comparison.toAtomic resultType) first) =
      Probability.StandardBorel.toGiry resultType.standardBorel
        (Probability.map (Ch.Meaning.Space.Comparison.toAtomic resultType) second) :=
    Subtype.ext equal
  have mapped := congrArg (Probability.StandardBorel.ofGiry resultType.standardBorel) giry
  rw [Probability.StandardBorel.ofGiry_toGiry, Probability.StandardBorel.ofGiry_toGiry] at mapped
  have inverse : Hom.comp (Ch.Meaning.Space.Comparison.ofAtomic resultType)
        (Ch.Meaning.Space.Comparison.toAtomic resultType) = Hom.identity _ :=
    Hom.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic resultType)
  have back := congrArg (Probability.map (Ch.Meaning.Space.Comparison.ofAtomic resultType)).toFun
    mapped
  change (Hom.comp (Probability.map (Ch.Meaning.Space.Comparison.ofAtomic resultType))
      (Probability.map (Ch.Meaning.Space.Comparison.toAtomic resultType))) first =
    (Hom.comp (Probability.map (Ch.Meaning.Space.Comparison.ofAtomic resultType))
      (Probability.map (Ch.Meaning.Space.Comparison.toAtomic resultType))) second at back
  rw [← Probability.map_comp, inverse, Probability.map_id] at back
  exact back

/-- Evaluate a memoized function at two given keys as a QBS morphism. -/
noncomputable def readPairHom {key τ : Ty} (firstKey secondKey : (space key).Carrier) :
    Hom (space (.arrow key τ)) (space (.product τ τ)) :=
  QuasiBorel.Space.pair
    (Hom.comp (QuasiBorel.Space.evaluate (space key) (space τ))
      (QuasiBorel.Space.pair (Hom.identity _) (Hom.constant _ _ firstKey)))
    (Hom.comp (QuasiBorel.Space.evaluate (space key) (space τ))
      (QuasiBorel.Space.pair (Hom.identity _) (Hom.constant _ _ secondKey)))

/-- Diagonal duplication morphism `v ↦ (v, v)` on `space τ`. -/
noncomputable def diagHom (τ : Ty) : Hom (space τ) (space (.product τ τ)) :=
  QuasiBorel.Space.pair (Hom.identity (space τ)) (Hom.identity (space τ))

/-- Joint law of two lookups `(f k₁, f k₂)` on a memoized random function
`f ← mem body`: equals the diagonal pushforward of a single draw when
`k₁ = k₂`, and the independent product of the two draws when `k₁ ≠ k₂`. -/
@[trust_claim] theorem mem_pair_law_eq {context : Ctx} {key τ : Ty}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    (body : Code (key :: context) .prob τ) (bodySafe : Safe body Set.univ)
    (memSafe : Safe (.mem keyEvidence body) Set.univ)
    (input : (environment context).Carrier) (p₁ p₂ : (space key).Carrier) :
    Probability.map (readPairHom (τ := τ) p₁ p₂) (meaning (.mem keyEvidence body) memSafe input) =
      @ite _ (p₁ = p₂) (Classical.propDecidable _)
        (Probability.map (diagHom τ) (meaning body bodySafe (p₁, input)))
        (Probability.product (space τ) (space τ)
          (meaning body bodySafe (p₁, input), meaning body bodySafe (p₂, input))) := by
  have isProd : Measure.Pi.IsProduct
      (Ch.Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultType)
        (meaning (.mem keyEvidence body) memSafe input))
      (fun a => Ch.Meaning.FirstOrder.Values.lawMeasure .prob resultType
        (meaning body bodySafe (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a, input))) := by
    rw [Safe.Values.mem_firstOrder keyEvidence body bodySafe resultType]
    exact Ch.Meaning.Space.Countable.memValue_isProduct keyEvidence resultType
      (meaning body bodySafe) input
  let a₁ := Ch.Meaning.Space.Comparison.toAtomic keyEvidence.firstOrder p₁
  let a₂ := Ch.Meaning.Space.Comparison.toAtomic keyEvidence.firstOrder p₂
  have hp₁ : Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₁ = p₁ :=
    Ch.Meaning.Space.Comparison.ofAtomic_toAtomic keyEvidence.firstOrder p₁
  have hp₂ : Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₂ = p₂ :=
    Ch.Meaning.Space.Comparison.ofAtomic_toAtomic keyEvidence.firstOrder p₂
  have lhsMeasure :
      Ch.Meaning.FirstOrder.Values.lawMeasure .prob (.product resultType resultType)
        (Probability.map (readPairHom (τ := τ) p₁ p₂)
          (meaning (.mem keyEvidence body) memSafe input)) =
      (Ch.Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultType)
        (meaning (.mem keyEvidence body) memSafe input)).map
        (fun table => (table a₁, table a₂))
        (Measure.Space.pair_measurable
          (Measure.Space.coordinate_measurable
            (fun _ : key.denote Ch.Carrier.Base.base => resultType.space) a₁)
          (Measure.Space.coordinate_measurable
            (fun _ : key.denote Ch.Carrier.Base.base => resultType.space) a₂)) := by
    rw [Ch.Meaning.FirstOrder.Values.lawMeasure_eq, Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
    change (SFinite.ofProbability (Probability.map (readPairHom (τ := τ) p₁ p₂)
        (meaning (.mem keyEvidence body) memSafe input))).val.map _ _ =
      ((SFinite.ofProbability (meaning (.mem keyEvidence body) memSafe input)).val.map _ _).map _ _
    rw [SFinite.ofProbability_map, SFinite.map_val, Measure.map_comp]
    refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
    apply Measure.map_congr_function
    funext fn
    change (Ch.Meaning.Space.Comparison.toAtomic resultType (fn p₁),
        Ch.Meaning.Space.Comparison.toAtomic resultType (fn p₂)) =
      (Ch.Meaning.Space.Comparison.toAtomic resultType
          (fn (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₁)),
        Ch.Meaning.Space.Comparison.toAtomic resultType
          (fn (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₂)))
    rw [hp₁, hp₂]
  by_cases same : p₁ = p₂
  · rw [ite_eq_left same]
    apply lawMeasure_prob_injective (.product resultType resultType)
    rw [lhsMeasure]
    have ha : a₁ = a₂ := by subst same; rfl
    rw [← ha]
    have factor :
        ((Ch.Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultType)
            (meaning (.mem keyEvidence body) memSafe input)).map
          (fun table => (table a₁, table a₁))
          (Measure.Space.pair_measurable
            (Measure.Space.coordinate_measurable
              (fun _ : key.denote Ch.Carrier.Base.base => resultType.space) a₁)
            (Measure.Space.coordinate_measurable
              (fun _ : key.denote Ch.Carrier.Base.base => resultType.space) a₁))) =
        ((Ch.Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultType)
            (meaning (.mem keyEvidence body) memSafe input)).map
          (fun table => table a₁)
          (Measure.Space.coordinate_measurable
            (fun _ : key.denote Ch.Carrier.Base.base => resultType.space) a₁)).map
          (fun v => (v, v))
          (Measure.Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.identity _)) := by
      rw [Measure.map_comp]
    rw [factor]
    have hCoord :
        (Ch.Meaning.FirstOrder.Values.lawMeasure .prob (.memo keyEvidence resultType)
            (meaning (.mem keyEvidence body) memSafe input)).map
          (fun table => table a₁)
          (Measure.Space.coordinate_measurable
            (fun _ : key.denote Ch.Carrier.Base.base => resultType.space) a₁) =
        Ch.Meaning.FirstOrder.Values.lawMeasure .prob resultType
          (meaning body bodySafe (p₁, input)) := by
      refine (isProd.coordinate a₁).trans ?_
      rw [hp₁]
    rw [hCoord, Ch.Meaning.FirstOrder.Values.lawMeasure_eq,
      Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
    change ((SFinite.ofProbability (meaning body bodySafe (p₁, input))).val.map _ _).map _ _ =
      (SFinite.ofProbability (Probability.map (diagHom τ)
        (meaning body bodySafe (p₁, input)))).val.map _ _
    rw [SFinite.ofProbability_map, SFinite.map_val]
    refine (Measure.map_comp _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (Measure.map_comp _ _ _ _ _).symm
    apply Measure.map_congr_function
    funext x
    rfl
  · rw [ite_eq_right same]
    apply lawMeasure_prob_injective (.product resultType resultType)
    rw [lhsMeasure]
    have hneq : a₁ ≠ a₂ := fun eq => same (hp₁.symm.trans ((congrArg _ eq).trans hp₂))
    have hPair := isProd.pair_prod hneq
    refine hPair.trans ?_
    have hProdEq :
        Measure.prod
          (Ch.Meaning.FirstOrder.Values.lawMeasure .prob resultType
            (meaning body bodySafe (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₁, input)))
          (Ch.Meaning.FirstOrder.Values.lawMeasure .prob resultType
            (meaning body bodySafe (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₂, input)))
          (Measure.SigmaFinite.ofFinite (isProd.law_probability a₂).to_finite).toSFinite =
        Ch.Meaning.FirstOrder.Values.lawMeasure .prob (.product resultType resultType)
          (Probability.product (space τ) (space τ)
            (meaning body bodySafe (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₁, input),
              meaning body bodySafe (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₂, input))) := by
      symm
      rw [Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
      change (SFinite.ofProbability (Probability.product (space τ) (space τ) _)).val.map _ _ = _
      rw [Probability.ofProbability_product]
      have prodRead := Ch.Meaning.FirstOrder.ProductRead.product_read
        (Ch.Meaning.FirstOrder.Values.toAtomic_measurable resultType)
        (Ch.Meaning.FirstOrder.Values.toAtomic_measurable resultType)
        (SFinite.ofProbability (meaning body bodySafe
          (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₁, input)))
        (SFinite.ofProbability (meaning body bodySafe
          (Ch.Meaning.Space.Comparison.ofAtomic keyEvidence.firstOrder a₂, input)))
        (Measure.SigmaFinite.ofFinite (isProd.law_probability a₂).to_finite).toSFinite
        (Ch.Meaning.FirstOrder.Values.lawMeasure_eq .prob resultType _).symm
        (Ch.Meaning.FirstOrder.Values.lawMeasure_eq .prob resultType _).symm
      exact (Measure.map_congr_function _ _ _ (funext fun _ => rfl)).trans
        (prodRead.trans (Measure.prod_certificate_irrelevant _ _ _ _))
    refine hProdEq.trans ?_
    rw [hp₁, hp₂]

private theorem memTwoReads_law_as_pair {context : Ctx} {key τ result : Ty} {grade : Grade}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    (body : Code (key :: context) .prob τ) (firstKey secondKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result)
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed (Grade.join .prob (Grade.join .prob (Grade.join .prob grade))) (space result)
        (meaning (memTwoReads keyEvidence body firstKey secondKey cont)
          (memTwoReads_safe keyEvidence resultType bodySafe firstSafe secondSafe contSafe) input) =
      SFinite.bind
        (SFinite.ofProbability
          (Probability.map (readPairHom (τ := τ)
              (meaning firstKey firstSafe input) (meaning secondKey secondSafe input))
            (meaning (.mem keyEvidence body) (Safe.mem_firstOrder keyEvidence bodySafe resultType)
              input)))
        (Hom.comp (Laws.embed grade (space result))
          (Hom.comp (meaning cont contSafe)
            (QuasiBorel.Space.pair (QuasiBorel.Space.second (space τ) (space τ))
              (QuasiBorel.Space.pair (QuasiBorel.Space.first (space τ) (space τ))
                (Hom.constant _ _ input))))) := by
  let memSafe := Safe.mem_firstOrder keyEvidence bodySafe resultType
  let firstWeak := Safe.rename firstKey (Renaming.weaken (.arrow key τ)) firstSafe
  let readSecond : Renaming context (τ :: .arrow key τ :: context) :=
    Renaming.skip τ (Renaming.weaken (.arrow key τ))
  let secondWeak := Safe.rename secondKey readSecond secondSafe
  let read1Safe := Safe.ret (Safe.app (Safe.var .head) firstWeak)
  let read2Safe := Safe.ret (Safe.app (Safe.var (.tail .head)) secondWeak)
  let contRenSafe := Safe.rename cont (Renaming.lift (Renaming.lift (Renaming.weaken (.arrow key τ))))
    contSafe
  let inner2Safe := Safe.bind read2Safe contRenSafe
  let inner1Safe := Safe.bind read1Safe inner2Safe
  refine (bind_embed_everywhere (.mem keyEvidence body) _
      (memTwoReads_safe keyEvidence resultType bodySafe firstSafe secondSafe contSafe)
      memSafe inner1Safe input).trans ?_
  rw [SFinite.ofProbability_map, SFinite.bind_map]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro fn
  change Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result)
      (meaning _ inner1Safe (fn, input)) = _
  rw [bind_embed_everywhere _ _ inner1Safe read1Safe inner2Safe (fn, input)]
  have v1Eq : meaning (Phrase.ret (.app (.var .head)
        (firstKey.rename (Renaming.weaken (.arrow key τ))))) read1Safe
      (fn, input) =
      Laws.unit .prob (space τ) (fn (meaning firstKey firstSafe input)) := by
    rw [Safe.Rules.ret_everywhere_of _ read1Safe (Safe.app (Safe.var .head) firstWeak),
      Safe.Values.app_apply _ _ _ (Safe.var .head) firstWeak,
      Safe.Values.var_apply,
      rename_at firstKey firstSafe (Renaming.weaken (.arrow key τ)) firstWeak (fn, input) input
        (fun _ => rfl)]
    rfl
  rw [v1Eq, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  change Laws.embed (Grade.join .prob grade) (space result)
      (meaning _ inner2Safe (fn (meaning firstKey firstSafe input), fn, input)) = _
  rw [bind_embed_everywhere _ _ inner2Safe read2Safe contRenSafe
      (fn (meaning firstKey firstSafe input), fn, input)]
  have v2Eq : meaning (Phrase.ret (.app (.var (.tail .head))
        (secondKey.rename readSecond))) read2Safe
      (fn (meaning firstKey firstSafe input), fn, input) =
      Laws.unit .prob (space τ) (fn (meaning secondKey secondSafe input)) := by
    rw [Safe.Rules.ret_everywhere_of _ read2Safe (Safe.app (Safe.var (.tail .head)) secondWeak),
      Safe.Values.app_apply _ _ _ (Safe.var (.tail .head)) secondWeak,
      Safe.Values.var_apply]
    rw [rename_at secondKey secondSafe readSecond secondWeak
      (fn (meaning firstKey firstSafe input), fn, input) input (fun _ => rfl)]
    rfl
  rw [v2Eq, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  change Laws.embed grade (space result)
      (meaning (cont.rename _) contRenSafe
        (fn (meaning secondKey secondSafe input), fn (meaning firstKey firstSafe input), fn, input)) =
    Laws.embed grade (space result)
      (meaning cont contSafe
        (fn (meaning secondKey secondSafe input), fn (meaning firstKey firstSafe input), input))
  congr 1
  exact rename_at cont contSafe (Renaming.lift (Renaming.lift (Renaming.weaken (.arrow key τ))))
    contRenSafe
    (fn (meaning secondKey secondSafe input), fn (meaning firstKey firstSafe input), fn, input)
    (fn (meaning secondKey secondSafe input), fn (meaning firstKey firstSafe input), input)
    (fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail rest =>
          cases rest with
          | head => rfl
          | tail inner => rfl)

private theorem sharedSingleDrawCode_law_as_pair {context : Ctx} {key τ result : Ty}
    {grade : Grade} (body : Code (key :: context) .prob τ) (firstKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result)
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (contSafe : Safe cont Set.univ) (input : (environment context).Carrier) :
    Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result)
        (meaning (sharedSingleDrawCode body firstKey cont)
          (sharedSingleDrawCode_safe bodySafe firstSafe contSafe) input) =
      SFinite.bind
        (SFinite.ofProbability
          (Probability.map (diagHom τ) (meaning body bodySafe (meaning firstKey firstSafe input, input))))
        (Hom.comp (Laws.embed grade (space result))
          (Hom.comp (meaning cont contSafe)
            (QuasiBorel.Space.pair (QuasiBorel.Space.second (space τ) (space τ))
              (QuasiBorel.Space.pair (QuasiBorel.Space.first (space τ) (space τ))
                (Hom.constant _ _ input))))) := by
  let sub1Safe := callAtKey_safe bodySafe firstSafe
  let innerSafe := Safe.bind (Safe.ret (Safe.var .head)) contSafe
  refine (bind_embed_everywhere _ _ (sharedSingleDrawCode_safe bodySafe firstSafe contSafe)
      sub1Safe innerSafe input).trans ?_
  rw [callAtKey_apply body firstKey bodySafe firstSafe sub1Safe input,
    SFinite.ofProbability_map, SFinite.bind_map]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro v
  change Laws.embed (Grade.join .prob grade) (space result)
      (meaning _ innerSafe (v, input)) = _
  rw [bind_embed_everywhere _ _ innerSafe (Safe.ret (Safe.var .head)) contSafe (v, input)]
  have dupEq : meaning (Phrase.ret (Phrase.var .head)) (Safe.ret (Safe.var .head)) (v, input) =
      Laws.unit .prob (space τ) v := by
    rw [Safe.Rules.ret_everywhere_of _ _ (Safe.var .head), Safe.Values.var_apply]
    rfl
  rw [dupEq, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  rfl

private theorem independentTwoDrawsCode_law_as_pair {context : Ctx} {key τ result : Ty}
    {grade : Grade} (body : Code (key :: context) .prob τ)
    (firstKey secondKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result)
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result)
        (meaning (independentTwoDrawsCode body firstKey secondKey cont)
          (independentTwoDrawsCode_safe bodySafe firstSafe secondSafe contSafe) input) =
      SFinite.bind
        (SFinite.ofProbability
          (Probability.product (space τ) (space τ)
            (meaning body bodySafe (meaning firstKey firstSafe input, input),
              meaning body bodySafe (meaning secondKey secondSafe input, input))))
        (Hom.comp (Laws.embed grade (space result))
          (Hom.comp (meaning cont contSafe)
            (QuasiBorel.Space.pair (QuasiBorel.Space.second (space τ) (space τ))
              (QuasiBorel.Space.pair (QuasiBorel.Space.first (space τ) (space τ))
                (Hom.constant _ _ input))))) := by
  let sub1Safe := callAtKey_safe bodySafe firstSafe
  let sub2Safe := callAtKey_safe bodySafe secondSafe
  let sub2WeakSafe := Safe.rename _ (Renaming.weaken τ) sub2Safe
  let innerSafe := Safe.bind sub2WeakSafe contSafe
  refine (bind_embed_everywhere _ _
      (independentTwoDrawsCode_safe bodySafe firstSafe secondSafe contSafe)
      sub1Safe innerSafe input).trans ?_
  rw [callAtKey_apply body firstKey bodySafe firstSafe sub1Safe input,
    Probability.ofProbability_product, SFinite.product_apply, SFinite.bind_assoc]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro v₁
  change Laws.embed (Grade.join .prob grade) (space result) (meaning _ innerSafe (v₁, input)) =
    SFinite.bind (SFinite.strength (space τ) (space τ)
      (v₁, SFinite.ofProbability (meaning body bodySafe (meaning secondKey secondSafe input, input)))) _
  rw [bind_embed_everywhere _ _ innerSafe sub2WeakSafe contSafe (v₁, input),
    rename_at (body.call (.cons secondKey .id)) sub2Safe (Renaming.weaken τ)
      sub2WeakSafe (v₁, input) input (fun _ => rfl),
    callAtKey_apply body secondKey bodySafe secondSafe sub2Safe input]
  change SFinite.bind _ _ =
    SFinite.bind (SFinite.map (QuasiBorel.Space.pairLeft (space τ) (space τ) v₁) _) _
  rw [SFinite.bind_map]
  rfl

/-- Main shared-randomness preservation rule for countable keys (`Key`,
including `ℕ`) with dynamic `CoincidingKeys`: compiles `memTwoReads` into
`sharedTwoReadsCode`, preserving exact unnormalized integrals for every input
and admissible continuation (`bind` / `score`). -/
@[macro_inline, trust_claim] def circuitPreservesMemTwoReads {context : Ctx}
    {key τ result : Ty} {grade : Grade} {X : QSpace}
    {encode : Hom X (environment context)}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    (body : Code (key :: context) .prob τ)
    (firstKey secondKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result)
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ) :
    CircuitPreservesAnswer encode (Grade.join .prob (Grade.join .prob grade))
      (memTwoReads keyEvidence body firstKey secondKey cont) :=
  ofLawEq (sharedTwoReadsCode keyEvidence body firstKey secondKey cont)
    (memTwoReads_safe keyEvidence resultType bodySafe firstSafe secondSafe contSafe)
    (sharedTwoReadsCode_safe keyEvidence bodySafe firstSafe secondSafe contSafe)
    fun x => by
      let input := encode x
      have lhs := memTwoReads_law_as_pair keyEvidence resultType body firstKey secondKey cont
        bodySafe firstSafe secondSafe contSafe input
      have pairEq := mem_pair_law_eq keyEvidence resultType body bodySafe
        (Safe.mem_firstOrder keyEvidence bodySafe resultType) input
        (meaning firstKey firstSafe input) (meaning secondKey secondSafe input)
      have keyEqIff := Ch.Meaning.Memo.Keys.meaning_keyEq keyEvidence firstSafe secondSafe input
      by_cases same : meaning firstKey firstSafe input = meaning secondKey secondSafe input
      · have condTrue : meaning (Syntax.KeyCompare.keyEq keyEvidence firstKey secondKey)
            (Ch.Meaning.Memo.Keys.keyEq_safe keyEvidence firstSafe secondSafe) input = true :=
          keyEqIff.mpr same
        have rhs : Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result)
              (meaning (sharedTwoReadsCode keyEvidence body firstKey secondKey cont)
                (sharedTwoReadsCode_safe keyEvidence bodySafe firstSafe secondSafe contSafe) input) =
            Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result)
              (meaning (sharedSingleDrawCode body firstKey cont)
                (sharedSingleDrawCode_safe bodySafe firstSafe contSafe) input) :=
          congrArg (Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result))
            (codeIte_true
              (Ch.Meaning.Memo.Keys.keyEq_safe keyEvidence firstSafe secondSafe)
              (sharedSingleDrawCode_safe bodySafe firstSafe contSafe)
              (independentTwoDrawsCode_safe bodySafe firstSafe secondSafe contSafe)
              (sharedTwoReadsCode_safe keyEvidence bodySafe firstSafe secondSafe contSafe)
              input condTrue)
        refine rhs.trans ?_
        rw [lhs, pairEq, ite_eq_left same,
          sharedSingleDrawCode_law_as_pair body firstKey cont bodySafe firstSafe contSafe input]
      · have condFalse : meaning (Syntax.KeyCompare.keyEq keyEvidence firstKey secondKey)
            (Ch.Meaning.Memo.Keys.keyEq_safe keyEvidence firstSafe secondSafe) input = false := by
          cases h : meaning (Syntax.KeyCompare.keyEq keyEvidence firstKey secondKey)
              (Ch.Meaning.Memo.Keys.keyEq_safe keyEvidence firstSafe secondSafe) input
          · rfl
          · exact absurd (keyEqIff.mp h) same
        have rhs : Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result)
              (meaning (sharedTwoReadsCode keyEvidence body firstKey secondKey cont)
                (sharedTwoReadsCode_safe keyEvidence bodySafe firstSafe secondSafe contSafe) input) =
            Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result)
              (meaning (independentTwoDrawsCode body firstKey secondKey cont)
                (independentTwoDrawsCode_safe bodySafe firstSafe secondSafe contSafe) input) :=
          congrArg (Laws.embed (Grade.join .prob (Grade.join .prob grade)) (space result))
            (codeIte_false
              (Ch.Meaning.Memo.Keys.keyEq_safe keyEvidence firstSafe secondSafe)
              (sharedSingleDrawCode_safe bodySafe firstSafe contSafe)
              (independentTwoDrawsCode_safe bodySafe firstSafe secondSafe contSafe)
              (sharedTwoReadsCode_safe keyEvidence bodySafe firstSafe secondSafe contSafe)
              input condFalse)
        refine rhs.trans ?_
        rw [lhs, pairEq, ite_eq_right same,
          independentTwoDrawsCode_law_as_pair body firstKey secondKey cont bodySafe firstSafe
            secondSafe contSafe input]

/-- Static coinciding-key specialization: when `CoincidingKeys` holds at every
encoded input, `memTwoReads` compiles directly to the branch-free single-draw
circuit `sharedSingleDrawCode`. -/
@[macro_inline, trust_claim] def circuitPreservesMemTwoReadsCoinciding {context : Ctx}
    {key τ result : Ty} {grade : Grade} {X : QSpace}
    {encode : Hom X (environment context)}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    (body : Code (key :: context) .prob τ)
    (firstKey secondKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result)
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ)
    (coinciding : ∀ x, CoincidingKeys encode firstKey secondKey firstSafe secondSafe x) :
    CircuitPreservesAnswer encode (Grade.join .prob (Grade.join .prob grade))
      (memTwoReads keyEvidence body firstKey secondKey cont) :=
  ofLawEq (sharedSingleDrawCode body firstKey cont)
    (memTwoReads_safe keyEvidence resultType bodySafe firstSafe secondSafe contSafe)
    (sharedSingleDrawCode_safe bodySafe firstSafe contSafe)
    fun x => by
      have hSame : meaning firstKey firstSafe (encode x) = meaning secondKey secondSafe (encode x) :=
        coinciding x
      rw [memTwoReads_law_as_pair keyEvidence resultType body firstKey secondKey cont
          bodySafe firstSafe secondSafe contSafe (encode x),
        mem_pair_law_eq keyEvidence resultType body bodySafe
          (Safe.mem_firstOrder keyEvidence bodySafe resultType) (encode x)
          (meaning firstKey firstSafe (encode x)) (meaning secondKey secondSafe (encode x)),
        ite_eq_left hSame,
        sharedSingleDrawCode_law_as_pair body firstKey cont bodySafe firstSafe contSafe (encode x)]

/-- Static distinct-key specialization: when `DistinctKeys` holds at every
encoded input, `memTwoReads` compiles directly to the branch-free independent
product `independentTwoDrawsCode`. -/
@[macro_inline, trust_claim] def circuitPreservesMemTwoReadsDistinct {context : Ctx}
    {key τ result : Ty} {grade : Grade} {X : QSpace}
    {encode : Hom X (environment context)}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    (body : Code (key :: context) .prob τ)
    (firstKey secondKey : Val context key)
    (cont : Code (τ :: τ :: context) grade result)
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ)
    (distinct : ∀ x, DistinctKeys encode firstKey secondKey firstSafe secondSafe x) :
    CircuitPreservesAnswer encode (Grade.join .prob (Grade.join .prob grade))
      (memTwoReads keyEvidence body firstKey secondKey cont) :=
  ofLawEq (independentTwoDrawsCode body firstKey secondKey cont)
    (memTwoReads_safe keyEvidence resultType bodySafe firstSafe secondSafe contSafe)
    (independentTwoDrawsCode_safe bodySafe firstSafe secondSafe contSafe)
    fun x => by
      have hDiff : meaning firstKey firstSafe (encode x) ≠ meaning secondKey secondSafe (encode x) :=
        distinct x
      rw [memTwoReads_law_as_pair keyEvidence resultType body firstKey secondKey cont
          bodySafe firstSafe secondSafe contSafe (encode x),
        mem_pair_law_eq keyEvidence resultType body bodySafe
          (Safe.mem_firstOrder keyEvidence bodySafe resultType) (encode x)
          (meaning firstKey firstSafe (encode x)) (meaning secondKey secondSafe (encode x)),
        ite_eq_right hDiff,
        independentTwoDrawsCode_law_as_pair body firstKey secondKey cont bodySafe firstSafe
          secondSafe contSafe (encode x)]

/-- Compositional `MassAnswer` rule for dynamic `CoincidingKeys` memoization,
usable directly with `request ... : Mass ... := by apply_rule ...`. -/
@[macro_inline, trust_claim] def memTwoReadsMass {α : Type} {sourceSpace : Measure.Space α}
    {context : Ctx} {key τ result : Ty} {grade : Grade}
    {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    {body : Code (key :: context) .prob τ}
    {firstKey secondKey : Val context key}
    {cont : Code (τ :: τ :: context) grade result}
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ)
    (compiled : Exact.Encoded.MassAnswer sourceSpace env
      (sharedTwoReadsCode keyEvidence body firstKey secondKey cont) encoding) :
    Exact.Encoded.MassAnswer sourceSpace env
      (memTwoReads keyEvidence body firstKey secondKey cont) encoding :=
  massOfPreserves
    (circuitPreservesMemTwoReads keyEvidence resultType body firstKey secondKey cont
      bodySafe firstSafe secondSafe contSafe)
    compiled

/-- Compositional `ObservableIntegralAnswer` rule for dynamic `CoincidingKeys`
memoization. -/
@[macro_inline, trust_claim] def memTwoReadsObservableIntegral {α : Type}
    {sourceSpace : Measure.Space α} {context : Ctx} {key τ result : Ty} {grade : Grade}
    {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    {body : Code (key :: context) .prob τ}
    {firstKey secondKey : Val context key}
    {cont : Code (τ :: τ :: context) grade result}
    {observable : Val [result] (.real .nonneg)} {obsPure : Pure observable}
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ)
    (compiled : Exact.Encoded.ObservableIntegralAnswer sourceSpace env
      (sharedTwoReadsCode keyEvidence body firstKey secondKey cont) observable obsPure encoding) :
    Exact.Encoded.ObservableIntegralAnswer sourceSpace env
      (memTwoReads keyEvidence body firstKey secondKey cont) observable obsPure encoding :=
  observableIntegralOfPreserves
    (circuitPreservesMemTwoReads keyEvidence resultType body firstKey secondKey cont
      bodySafe firstSafe secondSafe contSafe)
    compiled

/-- Compositional `WeightedSamplerAnswer` rule for dynamic `CoincidingKeys`
memoization. -/
@[macro_inline, trust_claim] def memTwoReadsWeighted {α : Type} {sourceSpace : Measure.Space α}
    {context : Ctx} {key τ result : Ty} {grade : Grade}
    {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (keyEvidence : Key key) (resultType : Syntax.FirstOrder τ)
    {body : Code (key :: context) .prob τ}
    {firstKey secondKey : Val context key}
    {cont : Code (τ :: τ :: context) grade result}
    (bodySafe : Safe body Set.univ) (firstSafe : Safe firstKey Set.univ)
    (secondSafe : Safe secondKey Set.univ) (contSafe : Safe cont Set.univ)
    (compiled : Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env
      (sharedTwoReadsCode keyEvidence body firstKey secondKey cont) encoding) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env
      (memTwoReads keyEvidence body firstKey secondKey cont) encoding :=
  encodedWeightedOfPreserves
    (circuitPreservesMemTwoReads keyEvidence resultType body firstKey secondKey cont
      bodySafe firstSafe secondSafe contSafe)
    compiled

/-- Multi-query sparse lazy bridge: for any Boolean-valued memoizer and any
finite adaptive query tree `queries` (which may revisit coinciding keys), the
event mass under `Code.mem` equals `Measure.Memo.Sparse.run` with cache
lookup. -/
@[trust_claim] theorem memBoolQuery_event_eq_sparse {context : Ctx} {key : Ty}
    {env : FirstOrderContext context} (keyEvidence : Key key)
    {body : Code (key :: context) .prob .bool}
    (memInterp : Meaning.Safe.FirstOrder.FirstOrderInterpretation env (.memo keyEvidence .bool)
      (.mem keyEvidence body))
    (bodyInterp : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons keyEvidence.firstOrder env) .bool body)
    (ρ : Env Ch.Carrier.Base.base context) {α : Type}
    (queries : Measure.Memo.Query α (key.denote Ch.Carrier.Base.base)) (event : Measure.Set α) :
    memInterp.kernel ρ (Measure.Set.preimage queries.eval event) =
      Measure.Memo.Sparse.run (Measure.Memo.bodyBias bodyInterp.kernel ρ) [] queries event :=
  memInterp.kernel_mem_lazy keyEvidence bodyInterp ρ queries event

end CountableCoincidingKeys

section Counterexample

/-- Fair Bernoulli threshold `1/2` in the unit interval. -/
def halfThreshold : Syntax.Type.Domain.RatIn .unitInterval :=
  ⟨1 /. 2, by decide +kernel⟩

/-- Fair Bernoulli memo body over natural-number keys. -/
def fairNatBody : Code [.nat] .prob .bool :=
  Code.flip halfThreshold

/-- Scored continuation awarding weight `2` per `true` read (total factor `4`
on `(true, true)`, `2` on mixed, `1` on `(false, false)`). -/
def scoredPairCont : Code [.bool, .bool] .sfin .unit :=
  ch% first, second ⊢ do
    score (if first then (2 : ℝ≥0) else 1)
    score (if second then (2 : ℝ≥0) else 1)

private theorem fairFlip_mass_true {context : Ctx}
    (safe : Safe (Code.flip (context := context) halfThreshold) Set.univ)
    (input : (environment context).Carrier) :
    (SFinite.ofProbability (meaning (Code.flip halfThreshold) safe input)).val
        (Set.singleton true) =
      ENNReal.finite (NNReal.ofRat (1 /. 2) (by decide +kernel)) := by
  have h := Ch.Meaning.Fix.Generator.flip_true halfThreshold safe
    (Safe.Region.everywhere context input)
  rw [Safe.Meaning.meaningOn_eq_meaning _ safe safe] at h
  exact h

private theorem fairFlip_mass_false {context : Ctx}
    (safe : Safe (Code.flip (context := context) halfThreshold) Set.univ)
    (input : (environment context).Carrier) :
    (SFinite.ofProbability (meaning (Code.flip halfThreshold) safe input)).val
        (Set.singleton false) =
      ENNReal.finite (NNReal.ofRat (1 /. 2) (by decide +kernel)) := by
  let μ := (SFinite.ofProbability (meaning (Code.flip halfThreshold) safe input)).val
  have hprob : μ.IsProbability := SFinite.ofProbability_probability _
  have hsum : ENNReal.add (μ (Set.singleton false)) (μ (Set.singleton true)) = ENNReal.one := by
    have hconst : Measure.lintegral μ (fun _ => ENNReal.one) = ENNReal.one := by
      rw [Measure.lintegral_const, ENNReal.one_mul]
      exact hprob.univ_eq_one
    have hl := lintegral_spaceBool μ (fun _ => ENNReal.one)
    rw [ENNReal.mul_one, ENNReal.mul_one] at hl
    exact hl.symm.trans hconst
  rw [fairFlip_mass_true safe input] at hsum
  have hhalf : ENNReal.add (ENNReal.finite (NNReal.ofRat (1 /. 2) (by decide +kernel)))
      (ENNReal.finite (NNReal.ofRat (1 /. 2) (by decide +kernel))) = ENNReal.one := by
    change ENNReal.finite (NNReal.add (NNReal.ofRat (1 /. 2) (by decide +kernel))
      (NNReal.ofRat (1 /. 2) (by decide +kernel))) = ENNReal.finite NNReal.one
    rw [← NNReal.ofRat_add, ← NNReal.ofRat_one]
    congr 1
    apply NNReal.ofRat_congr
    decide +kernel
  have hfin : ENNReal.Finite (μ (Set.singleton false)) :=
    hprob.to_finite.apply _
  obtain ⟨r, hr⟩ := ENNReal.exists_finite_of_finite hfin
  rw [hr] at hsum
  have hrAdd : NNReal.add r (NNReal.ofRat (1 /. 2) (by decide +kernel)) =
      NNReal.add (NNReal.ofRat (1 /. 2) (by decide +kernel))
        (NNReal.ofRat (1 /. 2) (by decide +kernel)) :=
    ENNReal.finite_injective (hsum.trans hhalf.symm)
  exact hr.trans (congrArg ENNReal.finite (NNReal.add_right_cancel hrAdd))

private theorem fairFlip_lintegral {context : Ctx}
    (safe : Safe (Code.flip (context := context) halfThreshold) Set.univ)
    (input : (environment context).Carrier) (payoff : Bool → ENNReal) :
    lintegral (SFinite.ofProbability (meaning (Code.flip halfThreshold) safe input)).val payoff =
      ENNReal.add
        (ENNReal.mul (ENNReal.finite (NNReal.ofRat (1 /. 2) (by decide +kernel))) (payoff false))
        (ENNReal.mul (ENNReal.finite (NNReal.ofRat (1 /. 2) (by decide +kernel))) (payoff true)) := by
  have h := lintegral_spaceBool
    (SFinite.ofProbability (meaning (Code.flip halfThreshold) safe input)).val payoff
  rw [fairFlip_mass_false safe input, fairFlip_mass_true safe input] at h
  exact h

/-- Explicit non-vacuity counterexample on coinciding natural-number keys
(`k₁ = k₂ = 0`): under exact shared `mem` semantics, the unnormalized mass of
`scoredPairCont` is `5/2`, whereas naive independent product factorization
(`independentTwoDrawsCode`) yields `9/4 ≠ 5/2`. -/
@[trust_claim] theorem naive_product_score_mismatch :
    let src := memTwoReads .nat fairNatBody (.nat 0) (.nat 0) scoredPairCont
    let naive := independentTwoDrawsCode fairNatBody (.nat 0) (.nat 0) scoredPairCont
    let bodySafe : Safe fairNatBody Set.univ := codeFlip_safe halfThreshold
    let contSafe : Safe scoredPairCont Set.univ :=
      Safe.bind
        (Safe.score (Safe.ite (Safe.var (.tail .head))
          (Safe.literal (.real .nonneg) _) (Safe.literal (.real .nonneg) _)))
        (Safe.score (Safe.ite (Safe.var (.tail .head))
          (Safe.literal (.real .nonneg) _) (Safe.literal (.real .nonneg) _)))
    let srcSafe := memTwoReads_safe .nat .bool bodySafe (Safe.nat 0) (Safe.nat 0) contSafe
    let naiveSafe := independentTwoDrawsCode_safe bodySafe (Safe.nat 0) (Safe.nat 0) contSafe
    SFinite.mass (space .unit)
        (Laws.embed (Grade.join .prob (Grade.join .prob (Grade.join .prob .sfin))) (space .unit)
          (meaning src srcSafe ())) =
        ENNReal.finite (NNReal.ofRat (5 /. 2) (by decide +kernel)) ∧
      SFinite.mass (space .unit)
        (Laws.embed (Grade.join .prob (Grade.join .prob .sfin)) (space .unit)
          (meaning naive naiveSafe ())) =
        ENNReal.finite (NNReal.ofRat (9 /. 4) (by decide +kernel)) ∧
      SFinite.mass (space .unit)
        (Laws.embed (Grade.join .prob (Grade.join .prob (Grade.join .prob .sfin))) (space .unit)
          (meaning src srcSafe ())) ≠
        SFinite.mass (space .unit)
          (Laws.embed (Grade.join .prob (Grade.join .prob .sfin)) (space .unit)
            (meaning naive naiveSafe ())) := by
  intro src naive bodySafe contSafe srcSafe naiveSafe
  have contMass : ∀ v₁ v₂ : Bool,
      SFinite.mass (space .unit) (meaning scoredPairCont contSafe (v₂, v₁, ())) =
        ENNReal.mul
          (ENNReal.finite (if v₁ then NNReal.ofRat 2 (by decide +kernel) else NNReal.ofRat 1 (by decide +kernel)))
          (ENNReal.finite (if v₂ then NNReal.ofRat 2 (by decide +kernel) else NNReal.ofRat 1 (by decide +kernel))) := by
    intro v₁ v₂
    let lit2 : Val [.bool, .bool] (.real .nonneg) := .literal (.real .nonneg) ⟨2, by decide +kernel⟩
    let lit1 : Val [.bool, .bool] (.real .nonneg) := .literal (.real .nonneg) ⟨1, by decide +kernel⟩
    let lit2' : Val [.unit, .bool, .bool] (.real .nonneg) := .literal (.real .nonneg) ⟨2, by decide +kernel⟩
    let lit1' : Val [.unit, .bool, .bool] (.real .nonneg) := .literal (.real .nonneg) ⟨1, by decide +kernel⟩
    have w1Safe : Safe (Phrase.ite (Phrase.var (.tail .head)) lit2 lit1) Set.univ :=
      Safe.ite (Safe.var (.tail .head)) (Safe.literal _ _) (Safe.literal _ _)
    have w2Safe : Safe (Phrase.ite (Phrase.var (.tail .head)) lit2' lit1') Set.univ :=
      Safe.ite (Safe.var (.tail .head)) (Safe.literal _ _) (Safe.literal _ _)
    have hBind := bind_embed_everywhere (Code.score (Phrase.ite (Phrase.var (.tail .head)) lit2 lit1))
      (Code.score (Phrase.ite (Phrase.var (.tail .head)) lit2' lit1'))
      contSafe (Safe.score w1Safe) (Safe.score w2Safe) (v₂, v₁, ())
    have hMassBind : SFinite.mass (space .unit) (meaning scoredPairCont contSafe (v₂, v₁, ())) =
        SFinite.mass (space .unit)
          (SFinite.bind
            (meaning (Code.score (Phrase.ite (Phrase.var (.tail .head)) lit2 lit1))
              (Safe.score w1Safe) (v₂, v₁, ()))
            (Hom.comp (Laws.embed .sfin (space .unit))
              (Hom.comp (meaning (Code.score (Phrase.ite (Phrase.var (.tail .head)) lit2' lit1'))
                  (Safe.score w2Safe))
                (QuasiBorel.Space.pair (Hom.identity (space .unit))
                  (Hom.constant (space .unit) (environment [.bool, .bool]) (v₂, v₁, ())))))) :=
      congrArg (SFinite.mass (space .unit)) hBind
    rw [hMassBind, SFinite.mass_bind]
    have s1 : meaning (Code.score (Phrase.ite (Phrase.var (.tail .head)) lit2 lit1))
        (Safe.score w1Safe) (v₂, v₁, ()) =
        SFinite.map (Hom.constant _ _ ())
          (SFinite.score (ENNReal.finite
            (if v₁ then NNReal.ofRat 2 (by decide +kernel) else NNReal.ofRat 1 (by decide +kernel)))) := by
      rw [Safe.Rules.score_apply _ _ w1Safe, Ch.Meaning.Space.Primitive.scoreValue_apply,
        Safe.Values.ite_apply _ _ _ w1Safe (Safe.var _) (Safe.literal _ _) (Safe.literal _ _),
        Safe.Values.var_apply, Safe.Rules.literal_apply, Safe.Rules.literal_apply]
      cases v₁ <;> rfl
    have s2 : ∀ u : Unit,
        SFinite.mass (space .unit)
          (meaning (Code.score (Phrase.ite (Phrase.var (.tail .head)) lit2' lit1'))
            (Safe.score w2Safe) (u, v₂, v₁, ())) =
          ENNReal.finite (if v₂ then NNReal.ofRat 2 (by decide +kernel) else NNReal.ofRat 1 (by decide +kernel)) := by
      intro u
      rw [Safe.Rules.score_apply _ _ w2Safe, Ch.Meaning.Space.Primitive.scoreValue_apply,
        Safe.Values.ite_apply _ _ _ w2Safe (Safe.var _) (Safe.literal _ _) (Safe.literal _ _),
        Safe.Values.var_apply, Safe.Rules.literal_apply, Safe.Rules.literal_apply,
        SFinite.mass_map, SFinite.mass_score]
      cases v₂ <;> rfl
    refine (Measure.lintegral_congr _ s2).trans ?_
    rw [Measure.lintegral_const, ENNReal.mul_comm]
    change ENNReal.mul (SFinite.mass (space .unit)
        (meaning (Code.score (Phrase.ite (Phrase.var (.tail .head)) lit2 lit1))
          (Safe.score w1Safe) (v₂, v₁, ()))) _ = _
    rw [s1, SFinite.mass_map, SFinite.mass_score]
  have hSrc : SFinite.mass (space .unit)
      (Laws.embed (Grade.join .prob (Grade.join .prob (Grade.join .prob .sfin))) (space .unit)
        (meaning src srcSafe ())) =
      ENNReal.finite (NNReal.ofRat (5 /. 2) (by decide +kernel)) := by
    rw [memTwoReads_law_as_pair .nat .bool fairNatBody (.nat 0) (.nat 0) scoredPairCont
        bodySafe (Safe.nat 0) (Safe.nat 0) contSafe (),
      mem_pair_law_eq .nat .bool fairNatBody bodySafe
        (Safe.mem_firstOrder .nat bodySafe .bool) () _ _,
      ite_eq_left rfl, SFinite.ofProbability_map, SFinite.bind_map, SFinite.mass_bind,
      Safe.Rules.nat_apply]
    have hflip := fairFlip_lintegral bodySafe ((0 : Nat), ())
      (fun v => SFinite.mass (space .unit) (meaning scoredPairCont contSafe (v, v, ())))
    refine hflip.trans ?_
    rw [contMass false false, contMass true true]
    change ENNReal.finite (NNReal.add
        (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
          (NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) (NNReal.ofRat 1 (by decide +kernel))))
        (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
          (NNReal.mul (NNReal.ofRat 2 (by decide +kernel)) (NNReal.ofRat 2 (by decide +kernel))))) = _
    rw [← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul,
      ← NNReal.ofRat_add]
    congr 1
    apply NNReal.ofRat_congr
    decide +kernel
  have hNaive : SFinite.mass (space .unit)
      (Laws.embed (Grade.join .prob (Grade.join .prob .sfin)) (space .unit)
        (meaning naive naiveSafe ())) =
      ENNReal.finite (NNReal.ofRat (9 /. 4) (by decide +kernel)) := by
    rw [independentTwoDrawsCode_law_as_pair fairNatBody (.nat 0) (.nat 0) scoredPairCont
        bodySafe (Safe.nat 0) (Safe.nat 0) contSafe (),
      Probability.ofProbability_product, SFinite.product_apply, SFinite.bind_assoc,
      SFinite.mass_bind, Safe.Rules.nat_apply]
    have hInner : ∀ v₁ : Bool,
        SFinite.mass (space .unit)
          (SFinite.bind
            (SFinite.strength (space .bool) (space .bool)
              (v₁, SFinite.ofProbability (meaning fairNatBody bodySafe ((0 : Nat), ()))))
            (Hom.comp (Laws.embed .sfin (space .unit))
              (Hom.comp (meaning scoredPairCont contSafe)
                (QuasiBorel.Space.pair (QuasiBorel.Space.second (space .bool) (space .bool))
                  (QuasiBorel.Space.pair (QuasiBorel.Space.first (space .bool) (space .bool))
                    (Hom.constant _ _ ())))))) =
          ENNReal.mul
            (ENNReal.finite (if v₁ then NNReal.ofRat 2 (by decide +kernel) else NNReal.ofRat 1 (by decide +kernel)))
            (ENNReal.finite (NNReal.ofRat (3 /. 2) (by decide +kernel))) := by
      intro v₁
      change SFinite.mass (space .unit)
          (SFinite.bind (SFinite.map (QuasiBorel.Space.pairLeft (space .bool) (space .bool) v₁)
            (SFinite.ofProbability (meaning fairNatBody bodySafe ((0 : Nat), ())))) _) = _
      rw [SFinite.bind_map, SFinite.mass_bind]
      have hflip := fairFlip_lintegral bodySafe ((0 : Nat), ())
        (fun v₂ => SFinite.mass (space .unit) (meaning scoredPairCont contSafe (v₂, v₁, ())))
      refine hflip.trans ?_
      rw [contMass v₁ false, contMass v₁ true]
      cases v₁
      · change ENNReal.finite (NNReal.add
            (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
              (NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) (NNReal.ofRat 1 (by decide +kernel))))
            (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
              (NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) (NNReal.ofRat 2 (by decide +kernel))))) =
          ENNReal.finite (NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) (NNReal.ofRat (3 /. 2) (by decide +kernel)))
        rw [← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul,
          ← NNReal.ofRat_add, ← NNReal.ofRat_mul]
        congr 1
        apply NNReal.ofRat_congr
        decide +kernel
      · change ENNReal.finite (NNReal.add
            (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
              (NNReal.mul (NNReal.ofRat 2 (by decide +kernel)) (NNReal.ofRat 1 (by decide +kernel))))
            (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
              (NNReal.mul (NNReal.ofRat 2 (by decide +kernel)) (NNReal.ofRat 2 (by decide +kernel))))) =
          ENNReal.finite (NNReal.mul (NNReal.ofRat 2 (by decide +kernel)) (NNReal.ofRat (3 /. 2) (by decide +kernel)))
        rw [← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul,
          ← NNReal.ofRat_add, ← NNReal.ofRat_mul]
        congr 1
        apply NNReal.ofRat_congr
        decide +kernel
    have hOuter := fairFlip_lintegral bodySafe ((0 : Nat), ())
      (fun v₁ => SFinite.mass (space .unit)
        (SFinite.bind
          (SFinite.strength (space .bool) (space .bool)
            (v₁, SFinite.ofProbability (meaning fairNatBody bodySafe ((0 : Nat), ()))))
          (Hom.comp (Laws.embed .sfin (space .unit))
            (Hom.comp (meaning scoredPairCont contSafe)
              (QuasiBorel.Space.pair (QuasiBorel.Space.second (space .bool) (space .bool))
                (QuasiBorel.Space.pair (QuasiBorel.Space.first (space .bool) (space .bool))
                  (Hom.constant _ _ ())))))))
    refine hOuter.trans ?_
    rw [hInner false, hInner true]
    change ENNReal.finite (NNReal.add
        (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
          (NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) (NNReal.ofRat (3 /. 2) (by decide +kernel))))
        (NNReal.mul (NNReal.ofRat (1 /. 2) (by decide +kernel))
          (NNReal.mul (NNReal.ofRat 2 (by decide +kernel)) (NNReal.ofRat (3 /. 2) (by decide +kernel))))) = _
    rw [← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul, ← NNReal.ofRat_mul,
      ← NNReal.ofRat_add]
    congr 1
    apply NNReal.ofRat_congr
    decide +kernel
  refine ⟨hSrc, hNaive, ?_⟩
  rw [hSrc, hNaive]
  intro eq
  have ratEq : (5 /. 2 : Rat) = (9 /. 4 : Rat) :=
    NNReal.ofRat_injective (ENNReal.finite_injective eq)
  exact absurd ratEq (by decide +kernel)

end Counterexample

end RePPL.Inference.Circuits.SharedRandomness

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
