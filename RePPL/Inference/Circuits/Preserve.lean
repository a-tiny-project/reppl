module

public import RePPL.Inference.Core.Law
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Weighted.LawEstimate
public import RePPL.Inference.Circuits.Discrete.Runtime
meta import Trust.Claim

@[expose] public section

/-! # Compositional exact unnormalized preservation for probabilistic circuits

A compiled circuit program preserves a source program at an encoding when both
denote the same unnormalized s-finite law at every encoded environment
(`circuitPreservesAt`). By `Measure.eq_iff_lintegral`, this is equivalent to
exact preservation of every measurable nonnegative unnormalized integral
(`sat_circuitPreservesAt_iff_lintegral`), including zero-mass and unnormalized
scored programs.

Preservation composes across `bind`, continuations, `score`, `sumCases`, and
grade lifting, and transports `Mass`, `Integral`, `WeightedSampler`, and
`MassEstimateAnswer` answers from a compiled circuit back to the source. Leaf
`CheckedTable` WMC certificates plug directly into these rules. -/

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Preserve

open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Inference.Core.Law RePPL.Inference.Exact.Law RePPL.Inference.Exact.Law.Continuous.Law

section Request

/-- Request a compiled Church program of grade `compiledGrade` whose
unnormalized s-finite law equals the source program's law at every environment
reached by `encode`. -/
@[trust_claim] noncomputable def circuitPreservesAt {context : Ctx} {X : QSpace}
    (encode : Hom X (environment context)) (compiledGrade : Grade) (result : Ty) :
    Core.Request (LawFamily (environment context) (space result)) :=
  Core.Request.request (lawInterfaceAt context compiledGrade result)
    fun target compiled => ∀ x, compiled (encode x) = target (encode x)

/-- Exact law preservation at every encoded environment is equivalent to exact
preservation of every measurable nonnegative unnormalized integral at every
encoded environment. -/
@[trust_claim] theorem sat_circuitPreservesAt_iff_lintegral {context : Ctx} {X : QSpace}
    (encode : Hom X (environment context)) (compiledGrade : Grade) (result : Ty)
    (target compiled : LawFamily (environment context) (space result)) :
    Core.Request.Sat (circuitPreservesAt encode compiledGrade result) target compiled ↔
      ∀ x (integrand : (space result).Carrier → ENNReal),
        ENNRealMeasurable (space result).toMeasurable integrand →
        lintegral (compiled (encode x)).val integrand =
          lintegral (target (encode x)).val integrand := by
  constructor
  · intro same x integrand _
    rw [same x]
  · intro integrals x
    apply SFinite.Law.ext
    exact (Measure.eq_iff_lintegral _ _).mpr (integrals x)

/-- A completed exact-preservation answer for `source` delivered as an
executable Church program of grade `compiledGrade`. -/
noncomputable abbrev CircuitPreservesAnswer {context : Ctx} {X : QSpace}
    (encode : Hom X (environment context)) {sourceGrade : Grade} (compiledGrade : Grade)
    {result : Ty} (source : Code context sourceGrade result) :=
  LawAnswer (circuitPreservesAt encode compiledGrade result) source

/-- Encoded first-order view of `CircuitPreservesAnswer`. -/
noncomputable abbrev EncodedPreservesAnswer {α : Type} {sourceSpace : Measure.Space α}
    {context : Ctx} {environment : FirstOrderContext context}
    {sourceGrade : Grade} (compiledGrade : Grade) {result : Ty}
    (source : Code context sourceGrade result)
    (encoding : Exact.Encoded.Encoding sourceSpace environment := by infer_encoding) :=
  CircuitPreservesAnswer (Exact.Encoded.lawEncoding encoding.measurable) compiledGrade source

end Request

section Accessors

variable {context : Ctx} {X : QSpace} {encode : Hom X (environment context)}
  {sourceGrade compiledGrade : Grade} {result : Ty} {source : Code context sourceGrade result}

/-- Construct a preservation answer from safe interpretations of the source and
compiled programs and pointwise equality of their embedded s-finite laws at all
encoded environments. -/
@[macro_inline, trust_claim] def ofLawEq
    (compiled : Code context compiledGrade result)
    (sourceSafe : Safe source Set.univ)
    (compiledSafe : Safe compiled Set.univ)
    (same : ∀ x,
      Laws.embed compiledGrade (space result) (meaning compiled compiledSafe (encode x)) =
        Laws.embed sourceGrade (space result) (meaning source sourceSafe (encode x))) :
    CircuitPreservesAnswer encode compiledGrade source where
  exhibit := compiled
  holds :=
    ⟨Hom.comp (Laws.embed sourceGrade (space result)) (meaning source sourceSafe),
      Hom.comp (Laws.embed compiledGrade (space result)) (meaning compiled compiledSafe),
      lawDenotation source sourceSafe, same, ⟨compiledSafe, rfl⟩⟩

/-- Construct a preservation answer from a global `LawRefines` witness. -/
@[macro_inline, trust_claim] def ofLawRefines
    {compiled : Code context sourceGrade result}
    (refines : Rewrite.LawRefines source compiled)
    (sourceSafe : Safe source Set.univ) :
    CircuitPreservesAnswer encode sourceGrade source where
  exhibit := compiled
  holds := by
    obtain ⟨compiledSafe, same⟩ := refines.meaning sourceSafe
    exact ⟨_, _, lawDenotation source sourceSafe,
      fun x => congrArg (fun f => Laws.embed sourceGrade (space result) (f (encode x))) same,
      ⟨compiledSafe, rfl⟩⟩

/-- Construct a preservation answer from a global `LawJoins` witness. -/
@[macro_inline, trust_claim] def ofLawJoins
    {compiled : Code context sourceGrade result}
    (joins : Rewrite.LawJoins source compiled)
    (sourceSafe : Safe source Set.univ)
    (compiledSafe : Safe compiled Set.univ) :
    CircuitPreservesAnswer encode sourceGrade source :=
  ofLawEq compiled sourceSafe compiledSafe fun x =>
    congrArg (fun f => Laws.embed sourceGrade (space result) (f (encode x)))
      (joins.meaning_eq sourceSafe compiledSafe)

/-- Every completed preservation answer witnesses exact law equality between its
delivered circuit and the source program at every encoded environment. -/
@[trust_claim] theorem CircuitPreservesAnswer.law_eq
    (answer : CircuitPreservesAnswer encode compiledGrade source)
    (sourceSafe : Safe source Set.univ)
    (compiledSafe : Safe answer.exhibit Set.univ) (x : X.Carrier) :
    Laws.embed compiledGrade (space result) (meaning answer.exhibit compiledSafe (encode x)) =
      Laws.embed sourceGrade (space result) (meaning source sourceSafe (encode x)) := by
  obtain ⟨_, _, ⟨sSafe, rfl⟩, satisfied, ⟨cSafe, rfl⟩⟩ := answer.holds
  exact satisfied x

/-- Every completed preservation answer preserves every nonnegative unnormalized
integral at every encoded environment. -/
@[trust_claim] theorem CircuitPreservesAnswer.lintegral_eq
    (answer : CircuitPreservesAnswer encode compiledGrade source)
    (sourceSafe : Safe source Set.univ)
    (compiledSafe : Safe answer.exhibit Set.univ) (x : X.Carrier)
    (integrand : (space result).Carrier → ENNReal) :
    lintegral
        (Laws.embed compiledGrade (space result) (meaning answer.exhibit compiledSafe (encode x))).val
        integrand =
      lintegral
        (Laws.embed sourceGrade (space result) (meaning source sourceSafe (encode x))).val
        integrand :=
  congrArg (fun law => lintegral law.val integrand)
    (answer.law_eq sourceSafe compiledSafe x)

/-- Every completed preservation answer preserves the unnormalized total mass at
every encoded environment. -/
@[trust_claim] theorem CircuitPreservesAnswer.mass_eq
    (answer : CircuitPreservesAnswer encode compiledGrade source)
    (sourceSafe : Safe source Set.univ)
    (compiledSafe : Safe answer.exhibit Set.univ) (x : X.Carrier) :
    SFinite.mass (space result)
        (Laws.embed compiledGrade (space result) (meaning answer.exhibit compiledSafe (encode x))) =
      SFinite.mass (space result)
        (Laws.embed sourceGrade (space result) (meaning source sourceSafe (encode x))) :=
  congrArg (SFinite.mass (space result)) (answer.law_eq sourceSafe compiledSafe x)

end Accessors

section Composition

/-- Reflexivity: every safe program preserves itself. -/
@[macro_inline, trust_claim] def refl {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    (source : Code context grade result) (safe : Safe source Set.univ) :
    CircuitPreservesAnswer encode grade source :=
  ofLawEq source safe safe fun _ => rfl

/-- Reindexing along any covering encoding keeps the same compiled exhibit. -/
@[macro_inline, trust_claim] def reencode {context : Ctx} {X Y : QSpace}
    {encode : Hom X (environment context)} {encode' : Hom Y (environment context)}
    {sourceGrade compiledGrade : Grade} {result : Ty} {source : Code context sourceGrade result}
    (answer : CircuitPreservesAnswer encode compiledGrade source)
    (covers : ∀ y, ∃ x, encode x = encode' y) :
    CircuitPreservesAnswer encode' compiledGrade source where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, compiled, denotes, satisfied, realized⟩ := answer.holds
    refine ⟨target, compiled, denotes, fun y => ?_, realized⟩
    obtain ⟨x, same⟩ := covers y
    rw [← same]
    exact satisfied x

/-- Transitivity: compiling `source` to `mid` and `mid` to `final` compiles
`source` to `final`. -/
@[macro_inline, trust_claim] def trans {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)} {g₁ g₂ g₃ : Grade} {result : Ty}
    {source : Code context g₁ result}
    (first : CircuitPreservesAnswer encode g₂ source)
    (second : CircuitPreservesAnswer encode g₃ first.exhibit) :
    CircuitPreservesAnswer encode g₃ source where
  exhibit := second.exhibit
  holds := by
    obtain ⟨_, _, ⟨sSafe, rfl⟩, firstSat, ⟨mSafe, rfl⟩⟩ := first.holds
    obtain ⟨_, _, ⟨mSafe', rfl⟩, secondSat, ⟨fSafe, rfl⟩⟩ := second.holds
    exact ⟨_, _, lawDenotation source sSafe,
      fun x => (secondSat x).trans (firstSat x), ⟨fSafe, rfl⟩⟩

/-- Lifting a probability preservation answer to s-finite grade preserves the
lifted source with the same compiled exhibit. -/
@[macro_inline, trust_claim] def liftSource {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)} {compiledGrade : Grade} {result : Ty}
    {source : Code context .prob result}
    (answer : CircuitPreservesAnswer encode compiledGrade source) :
    CircuitPreservesAnswer encode compiledGrade (.lift source) :=
  answer.lift

/-- Compositional bind rule: compiling both the prefix and the continuation
under an extended encoding preserves the sequential composition `Code.bind`
at arbitrary grades, preserving all unnormalized integrals. -/
@[macro_inline, trust_claim] def bind {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {left₁ left₂ right₁ right₂ : Grade} {current result : Ty}
    {first : Code context left₁ current}
    {body : Code (current :: context) right₁ result}
    (firstPres : CircuitPreservesAnswer encode left₂ first)
    (bodyPres : CircuitPreservesAnswer (Weighted.Law.extendEncoding current encode) right₂ body) :
    CircuitPreservesAnswer encode (Grade.join left₂ right₂) (.bind first body) where
  exhibit := .bind firstPres.exhibit bodyPres.exhibit
  holds := by
    obtain ⟨_, _, ⟨firstSafe, rfl⟩, firstSat, ⟨cFirstSafe, rfl⟩⟩ := firstPres.holds
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, bodySat, ⟨cBodySafe, rfl⟩⟩ := bodyPres.holds
    refine ⟨_, _, lawDenotation _ (Safe.bind firstSafe bodySafe), fun x => ?_,
      ⟨Safe.bind cFirstSafe cBodySafe, rfl⟩⟩
    change Laws.embed (Grade.join left₂ right₂) (space result)
        (meaning (.bind firstPres.exhibit bodyPres.exhibit) (Safe.bind cFirstSafe cBodySafe) (encode x)) =
      Laws.embed (Grade.join left₁ right₁) (space result)
        (meaning (.bind first body) (Safe.bind firstSafe bodySafe) (encode x))
    rw [bind_embed_everywhere firstPres.exhibit bodyPres.exhibit _ cFirstSafe cBodySafe (encode x),
      bind_embed_everywhere first body _ firstSafe bodySafe (encode x)]
    have headEq : Laws.embed left₂ (space current) (meaning firstPres.exhibit cFirstSafe (encode x)) =
        Laws.embed left₁ (space current) (meaning first firstSafe (encode x)) :=
      firstSat x
    have tailEq : Hom.comp (Laws.embed right₂ (space result))
          (Hom.comp (meaning bodyPres.exhibit cBodySafe)
            (QuasiBorel.Space.pair (Hom.identity (space current))
              (Hom.constant (space current) (environment context) (encode x)))) =
        Hom.comp (Laws.embed right₁ (space result))
          (Hom.comp (meaning body bodySafe)
            (QuasiBorel.Space.pair (Hom.identity (space current))
              (Hom.constant (space current) (environment context) (encode x)))) :=
      Hom.ext fun value => bodySat (value, x)
    rw [headEq, tailEq]

/-- Continuation congruence: replacing a prefix block by a law-preserving
compiled circuit preserves the unnormalized measure under every safe
continuation (including arbitrary `bind` and `score` operations). -/
@[macro_inline, trust_claim] def continuation {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {left₁ left₂ right : Grade} {current result : Ty}
    {first : Code context left₁ current}
    {body : Code (current :: context) right result}
    (firstPres : CircuitPreservesAnswer encode left₂ first)
    (bodySafe : Safe body Set.univ) :
    CircuitPreservesAnswer encode (Grade.join left₂ right) (.bind first body) :=
  bind firstPres (refl body bodySafe)

/-- Score congruence: prefixing a compiled block with `Code.score weight`
preserves exact unnormalized mass and integrals (including zero score). -/
@[macro_inline, trust_claim] def bindScore {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {sourceGrade compiledGrade : Grade} {result : Ty}
    {weight : Val context (.real .nonneg)}
    {body : Code (.unit :: context) sourceGrade result}
    (weightSafe : Safe weight Set.univ)
    (bodyPres : CircuitPreservesAnswer (Weighted.Law.extendEncoding .unit encode) compiledGrade body) :
    CircuitPreservesAnswer encode (Grade.join .sfin compiledGrade) (.bind (.score weight) body) :=
  bind (refl (.score weight) (Safe.score weightSafe)) bodyPres

/-- Case-split congruence: compiling both arms of `Code.sumCases` preserves the
case split. -/
@[macro_inline, trust_claim] def sumCases {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {sourceGrade compiledGrade : Grade} {left right result : Ty}
    {scrutinee : Val context (.sum left right)}
    {first : Code (left :: context) sourceGrade result}
    {second : Code (right :: context) sourceGrade result}
    (scrutineeSafe : Safe scrutinee Set.univ)
    (firstPres : CircuitPreservesAnswer (Weighted.Law.extendEncoding left encode) compiledGrade first)
    (secondPres : CircuitPreservesAnswer (Weighted.Law.extendEncoding right encode) compiledGrade second) :
    CircuitPreservesAnswer encode compiledGrade (.sumCases scrutinee first second) where
  exhibit := .sumCases scrutinee firstPres.exhibit secondPres.exhibit
  holds := by
    obtain ⟨_, _, ⟨fSafe, rfl⟩, fSat, ⟨cfSafe, rfl⟩⟩ := firstPres.holds
    obtain ⟨_, _, ⟨sSafe, rfl⟩, sSat, ⟨csSafe, rfl⟩⟩ := secondPres.holds
    let safe : Safe (.sumCases scrutinee first second) Set.univ :=
      Safe.sumCases scrutineeSafe (Safe.safe_restrict first (fun _ _ => trivial) fSafe)
        (Safe.safe_restrict second (fun _ _ => trivial) sSafe)
    let cSafe : Safe (.sumCases scrutinee firstPres.exhibit secondPres.exhibit) Set.univ :=
      Safe.sumCases scrutineeSafe (Safe.safe_restrict firstPres.exhibit (fun _ _ => trivial) cfSafe)
        (Safe.safe_restrict secondPres.exhibit (fun _ _ => trivial) csSafe)
    refine ⟨_, _, lawDenotation _ safe, fun x => ?_, ⟨cSafe, rfl⟩⟩
    change Laws.embed compiledGrade (space result)
        (meaning (.sumCases scrutinee firstPres.exhibit secondPres.exhibit) cSafe (encode x)) =
      Laws.embed sourceGrade (space result)
        (meaning (.sumCases scrutinee first second) safe (encode x))
    rw [sumCases_everywhere scrutinee first second safe scrutineeSafe fSafe sSafe,
      sumCases_everywhere scrutinee firstPres.exhibit secondPres.exhibit cSafe scrutineeSafe
        cfSafe csSafe,
      Ch.Meaning.Space.Operations.sumCases_apply, Ch.Meaning.Space.Operations.sumCases_apply]
    cases value : meaning scrutinee scrutineeSafe (encode x) with
    | inl payload => exact fSat (payload, x)
    | inr payload => exact sSat (payload, x)

end Composition

section Transport

variable {context : Ctx} {X : QSpace} {encode : Hom X (environment context)}
  {sourceGrade compiledGrade : Grade} {result : Ty} {source : Code context sourceGrade result}

/-- Transport any exact nonnegative integral answer across a circuit
preservation answer, keeping the compiled scalar exhibit unchanged. -/
@[macro_inline, trust_claim] def integralOfPreserves
    {integrand : (space result).Carrier → ENNReal}
    (preserves : CircuitPreservesAnswer encode compiledGrade source)
    (compiled : IntegralAnswer encode preserves.exhibit integrand) :
    IntegralAnswer encode source integrand where
  exhibit := compiled.exhibit
  holds := by
    obtain ⟨_, _, ⟨sSafe, rfl⟩, same, ⟨cSafe, rfl⟩⟩ := preserves.holds
    obtain ⟨_, witness, ⟨cSafe', rfl⟩, sat, real⟩ := compiled.holds
    refine ⟨_, witness, lawDenotation source sSafe, fun x => ?_, real⟩
    have hSame :
        Laws.embed compiledGrade (space result) (meaning preserves.exhibit cSafe (encode x)) =
          Laws.embed sourceGrade (space result) (meaning source sSafe (encode x)) :=
      same x
    have hSat :
        lintegral
            (Laws.embed compiledGrade (space result)
              (meaning preserves.exhibit cSafe' (encode x))).val integrand =
          witness x :=
      sat x
    exact (congrArg (fun law => lintegral law.val integrand) hSame.symm).trans hSat

/-- Transport an encoded `MassAnswer` across a circuit preservation answer. -/
@[macro_inline, trust_claim] def massOfPreserves
    {α : Type} {sourceSpace : Measure.Space α} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (preserves : EncodedPreservesAnswer compiledGrade source encoding)
    (compiled : Exact.Encoded.MassAnswer sourceSpace env preserves.exhibit encoding) :
    Exact.Encoded.MassAnswer sourceSpace env source encoding :=
  integralOfPreserves preserves compiled

/-- Transport an encoded `ObservableIntegralAnswer` across a circuit
preservation answer. -/
@[macro_inline, trust_claim] def observableIntegralOfPreserves
    {α : Type} {sourceSpace : Measure.Space α} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    {observable : Val [result] (.real .nonneg)} {pure : Pure observable}
    (preserves : EncodedPreservesAnswer compiledGrade source encoding)
    (compiled : Exact.Encoded.ObservableIntegralAnswer sourceSpace env preserves.exhibit
      observable pure encoding) :
    Exact.Encoded.ObservableIntegralAnswer sourceSpace env source observable pure encoding :=
  integralOfPreserves preserves compiled

/-- Transport a properly-weighted sampler across a circuit preservation answer,
keeping the compiled weighted sampler exhibit unchanged. -/
@[macro_inline, trust_claim] def weightedOfPreserves
    (preserves : CircuitPreservesAnswer encode compiledGrade source)
    (compiled : LawAnswer (weightedSamplerAt encode result) preserves.exhibit) :
    LawAnswer (weightedSamplerAt encode result) source where
  exhibit := compiled.exhibit
  holds := by
    obtain ⟨_, _, ⟨sSafe, rfl⟩, same, ⟨cSafe, rfl⟩⟩ := preserves.holds
    obtain ⟨_, _, ⟨cSafe', rfl⟩, sat, ⟨samplerSafe, rfl⟩⟩ := compiled.holds
    refine ⟨_, _, lawDenotation source sSafe, fun x => ?_, ⟨samplerSafe, rfl⟩⟩
    exact (sat x).trans (same x)

/-- Transport an encoded `WeightedSamplerAnswer` across a circuit preservation
answer. -/
@[macro_inline, trust_claim] def encodedWeightedOfPreserves
    {α : Type} {sourceSpace : Measure.Space α} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    (preserves : EncodedPreservesAnswer compiledGrade source encoding)
    (compiled : Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env preserves.exhibit
      encoding) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env source encoding :=
  weightedOfPreserves preserves compiled

/-- Transport an unbiased mass estimator (`MassEstimateAnswer`) across a
circuit preservation answer. -/
@[macro_inline, trust_claim] def massEstimateOfPreserves
    (preserves : CircuitPreservesAnswer encode compiledGrade source)
    (compiled : Weighted.LawEstimate.MassEstimateAnswer encode preserves.exhibit) :
    Weighted.LawEstimate.MassEstimateAnswer encode source where
  exhibit := compiled.exhibit
  holds := by
    obtain ⟨_, _, ⟨sSafe, rfl⟩, same, ⟨cSafe, rfl⟩⟩ := preserves.holds
    obtain ⟨_, _, ⟨cSafe', rfl⟩, sat, ⟨estSafe, rfl⟩⟩ := compiled.holds
    have est := (Weighted.LawEstimate.massEstimate_sat _ _ _).mp
      ((Core.Request.pullback_sat _ _ _ _).mp sat)
    refine ⟨_, _, lawDenotation source sSafe, (Core.Request.pullback_sat _ _ _ _).mpr
      ((Weighted.LawEstimate.massEstimate_sat _ _ _).mpr fun x => ?_), ⟨estSafe, rfl⟩⟩
    exact (est x).trans (congrArg (SFinite.mass (space result)) (same x))

end Transport

section CheckedTableBridge

open RePPL.Inference.Exact.Blocks.TableBlock

/-- Lift a closed `CheckedTable` WMC certificate directly into a `MassAnswer`. -/
@[macro_inline, trust_claim] noncomputable def checkedTableMass
    {grade : Grade} {ty : Ty} {source : Code [] grade ty}
    {fragment : RePPL.Inference.Circuits.Discrete.Fragment source}
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :
    Exact.Encoded.MassAnswer Exact.Encoded.Encoding.emptyContext.space
      FirstOrderContext.nil source (Exact.Encoded.Encoding.closed FirstOrderContext.nil) :=
  tableMass (table.certificate meaning)

/-- Lift a closed `CheckedTable` WMC certificate directly into an encoded
`WeightedSamplerAnswer`. -/
@[macro_inline, trust_claim] noncomputable def checkedTableWeighted
    {grade : Grade} {ty : Ty} {source : Code [] grade ty}
    {fragment : RePPL.Inference.Circuits.Discrete.Fragment source}
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer Exact.Encoded.Encoding.emptyContext.space
      FirstOrderContext.nil source (Exact.Encoded.Encoding.closed FirstOrderContext.nil) :=
  table.answer meaning

/-- Lift a closed `CheckedTable` WMC certificate directly into an encoded
`ObservableIntegralAnswer`. -/
@[macro_inline, trust_claim] noncomputable def checkedTableObservableIntegral
    {grade : Grade} {ty : Ty} {source : Code [] grade ty}
    {fragment : RePPL.Inference.Circuits.Discrete.Fragment source}
    (table : RePPL.Inference.Circuits.Discrete.Table.CheckedTable fragment)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation FirstOrderContext.nil
      (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder source)
    (observable : Val [ty] (.real .nonneg))
    (obsPure : Pure observable := by rfl) :
    Exact.Encoded.ObservableIntegralAnswer Exact.Encoded.Encoding.emptyContext.space
      FirstOrderContext.nil source observable obsPure
      (Exact.Encoded.Encoding.closed FirstOrderContext.nil) :=
  tableIntegral (table.certificate meaning) obsPure
    (Exact.Encoded.Observable.lawIntegrand observable obsPure)
    (SFinite.weight_measurable
      (Hom.comp SFinite.finiteWeight
        (Hom.comp (⟨observable, obsPure⟩ : Scalar [ty]).eval
          (QuasiBorel.Space.pair (Hom.identity (space ty))
            (Hom.constant (space ty) (environment []) ())))))
    (fun outcome input => by
      cases input
      unfold Exact.Encoded.Observable.lawIntegrand Exact.Law.Continuous.Law.Scalar.eval
      congr 1
      have toAt := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning
        (FirstOrderContext.cons (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder
          FirstOrderContext.nil)
        (.real .nonneg) observable obsPure (Safe.of_pure obsPure Set.univ)
        (Ch.Meaning.Space.Comparison.ofAtomic
          (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder outcome, ())
      have hEnv : Ch.Meaning.FirstOrder.Values.toAtomicEnvironment
            (FirstOrderContext.cons
              (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder
              FirstOrderContext.nil)
            (Ch.Meaning.Space.Comparison.ofAtomic
              (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder outcome, ()) =
          (outcome, ()) := by
        refine Prod.ext ?_ rfl
        exact Ch.Meaning.Space.Comparison.toAtomic_ofAtomic
          (RePPL.Inference.Circuits.Discrete.Value.space fragment.shape).firstOrder outcome
      rw [hEnv] at toAt
      exact toAt.symm)

end CheckedTableBridge

end RePPL.Inference.Circuits.Preserve
