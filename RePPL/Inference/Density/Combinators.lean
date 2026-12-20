module

public import RePPL.Api
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Density.Densities.Joint
public import RePPL.Ch.Meaning.Safe.Images.Lookup
public import Probability.QuasiBorel.SFinite.Product
public import Probability.Measure.Kernel.Product.Density
public import RePPL.Ch.Meaning.Safe.WeightQuotient
public import RePPL.Inference.Density.Request
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! # Compositional density combinators at the law

These combinators build and compose `Density.Law.densityAt` and
`Density.Law.densityCodeAt` answers directly on quasi-Borel s-finite laws
without a `FirstOrderContext` premise:

- Pure substitution (`substAt`, `substCodeAt`) pulls any distribution or closed
  density answer into an arbitrary (including higher-order) context.
- Conditioning (`conditionRefAt`, `conditionRefCodeAt`, `conditionAt`,
  `conditionCodeAt`) reads a scored draw directly as `SFinite.weight`, without
  requiring first-order context or result types.
- `bindReturnAt` / `bindReturnCodeAt` strips a trailing `return x`.
- `jointAt` / `jointCodeAt` and `jointProductCodeAt` compose two dependent
  draws against `SFinite.product` or any first-order product measure.
- `quotientAt` / `quotientCodeAt` divides two densities against a common
  reference where the denominator is nonzero.
- `densityBindAt` / `densityBindCodeAt` marginalizes a continuation density
  against a prefix law by Fubini commutativity (`SFinite.bind_comm`). -/

set_option autoImplicit false

namespace RePPL.Inference.Density.Combinators

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal NNReal)
open Probability.Real.Construction
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Density.Law (densityAt densityCodeAt scalarWeight sectionWeight scalarToCode programLaw
  reindexWeight sectionWeight_reindex)

/-- Conditioning against the proposal's own law precedes general conditioning. -/
def conditionRefRank : Core.Rules.PolicyRank := { category := .exact, value := 1800 }

/-- Conditioning against an arbitrary reference law via the chain rule. -/
def conditionRank : Core.Rules.PolicyRank := { category := .exact, value := 1200 }

/-- Dependent joint pairs against a product reference law. -/
def jointProductRank : Core.Rules.PolicyRank := { category := .exact, value := 1200 }

/-- Stripping a trailing `return x` bind. -/
def bindReturnRank : Core.Rules.PolicyRank := { category := .exact, value := 1150 }

section Substitution

variable {Δ context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {grade : Grade} {ty : Ty}

theorem substLift_admitted {ty : Ty}
    {sub : Substitution Δ context} (subPure : ∀ {t : Ty} (v : Var Δ t), Core.Pure (sub v)) :
    Substitution.Admits (Substitution.lift (bound := ty) sub) := by
  intro t v h
  cases v with
  | head => exact h
  | tail v => exact (Phrase.admitted_rename _ _).trans (subPure v)

/-- Pull a scalar density answer over a parameter context `Δ` back along any
pure substitution `sub : Substitution Δ context` into an arbitrary context. -/
@[macro_inline, trust_claim] def substAt {program : Code Δ grade ty} {ref : SFinite.Law (space ty)}
    (base : Core.Law.LawAnswer (densityAt (Hom.identity (environment Δ)) ty (fun _ => ref)) program)
    (sub : Substitution Δ context)
    (subPure : ∀ {t : Ty} (v : Var Δ t), Core.Pure (sub v)) :
    Core.Law.LawAnswer (densityAt encode ty (fun _ => ref)) (program.subst sub) where
  exhibit :=
    ⟨base.exhibit.value.subst (Substitution.lift sub),
      Phrase.admitted_subst _ (substLift_admitted subPure) base.exhibit.executable⟩
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program base.target).mp base.denotation
    let subSafe : ∀ {t : Ty} (v : Var Δ t), Safe (sub v) Set.univ :=
      fun v => Safe.of_pure (subPure v) Set.univ
    let along := Hom.comp (Safe.Images.argumentMap sub subSafe) encode
    have progSubstSafe := Safe.subst program sub subSafe safe
    let baseWitness : Hom (Space.product (space ty) (environment Δ)) SFinite.weightSpace :=
      base.witness
    refine ⟨_, reindexWeight along baseWitness, Core.Law.lawDenotation _ progSubstSafe,
      fun x => ?_, fun x value => ?_⟩
    · have subEq := Safe.Images.subst_apply program safe sub subSafe (encode x)
      have baseSat := base.satisfaction (along x)
      rw [denotes] at baseSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning (program.subst sub) progSubstSafe (encode x)) = _
      rw [subEq, sectionWeight_reindex]
      exact baseSat
    · have valEq := Safe.Images.subst_lift_apply base.exhibit.value base.exhibit.safe sub subSafe
        value (encode x)
      exact (congrArg ENNReal.finite valEq).trans (base.realization (along x) value)

/-- Pull a code density answer over a parameter context `Δ` back along any
pure substitution `sub : Substitution Δ context` into an arbitrary context. -/
@[macro_inline, trust_claim] def substCodeAt {program : Code Δ grade ty}
    {ref : SFinite.Law (space ty)}
    (base : Core.Law.LawAnswer (densityCodeAt (Hom.identity (environment Δ)) ty (fun _ => ref))
      program)
    (sub : Substitution Δ context)
    (subPure : ∀ {t : Ty} (v : Var Δ t), Core.Pure (sub v)) :
    Core.Law.LawAnswer (densityCodeAt encode ty (fun _ => ref)) (program.subst sub) where
  exhibit := base.exhibit.subst (Substitution.lift sub)
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff program base.target).mp base.denotation
    obtain ⟨codeSafe, realized⟩ := base.realization
    let subSafe : ∀ {t : Ty} (v : Var Δ t), Safe (sub v) Set.univ :=
      fun v => Safe.of_pure (subPure v) Set.univ
    let along := Hom.comp (Safe.Images.argumentMap sub subSafe) encode
    have progSubstSafe := Safe.subst program sub subSafe safe
    have codeSubstSafe := Safe.subst base.exhibit (Substitution.lift sub)
      (Safe.Images.lift subSafe) codeSafe
    let baseWitness : Hom (Space.product (space ty) (environment Δ)) SFinite.weightSpace :=
      base.witness
    refine ⟨_, reindexWeight along baseWitness, Core.Law.lawDenotation _ progSubstSafe,
      fun x => ?_, codeSubstSafe, fun x value => ?_⟩
    · have subEq := Safe.Images.subst_apply program safe sub subSafe (encode x)
      have baseSat := base.satisfaction (along x)
      rw [denotes] at baseSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning (program.subst sub) progSubstSafe (encode x)) = _
      rw [subEq, sectionWeight_reindex]
      exact baseSat
    · obtain ⟨weight, law, eq⟩ := realized (along x) value
      refine ⟨weight, ?_, eq⟩
      exact (Safe.Images.subst_lift_apply base.exhibit codeSafe sub subSafe value (encode x)).trans law

end Substitution

section Condition

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {grade : Grade} {ty : Ty}

/-- Scoring a proposal draw and returning it reweights the proposal's law by
the score, at any context and any result type. -/
@[trust_claim] theorem condition_law {proposal : Code context grade ty}
    {likelihood : Val (ty :: context) (.real .nonneg)}
    (proposalSafe : Safe proposal Set.univ)
    (likelihoodSafe : Safe likelihood Set.univ)
    (safe : Safe (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head)))))
      Set.univ)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty)
        (Safe.Meaning.meaning
          (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) safe input) =
      SFinite.weight
        (Hom.comp finiteWeight
          (Hom.comp (Safe.Meaning.meaning likelihood likelihoodSafe)
            (Space.pair (Hom.identity (space ty))
              (Hom.constant (space ty) (environment context) input))))
        (Space.Monad.Laws.embed grade (space ty) (Safe.Meaning.meaning proposal proposalSafe input)) := by
  have scoreSafe : Safe (.score likelihood) Set.univ := Safe.score likelihoodSafe
  have retSafe : Safe (.ret (.var (.tail .head)) : Code (.unit :: ty :: context) .prob ty)
      Set.univ := Safe.ret (Safe.var _)
  have innerSafe : Safe (.bind (.score likelihood) (.ret (.var (.tail .head)))) Set.univ :=
    Safe.Meaning.bind_safe _ _ scoreSafe (Safe.safe_restrict _ (fun _ _ => trivial) retSafe)
  change Space.Monad.Laws.embed (Grade.join grade (Grade.join .sfin .prob)) (space ty)
      (Safe.Meaning.meaning
        (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) safe input) = _
  rw [Safe.Meaning.bind_embed_everywhere proposal _ safe proposalSafe innerSafe input,
    SFinite.weight_apply]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro value
  show Safe.Meaning.meaning (.bind (.score likelihood) (.ret (.var (.tail .head))))
      innerSafe (value, input) = _
  rw [show Safe.Meaning.meaning (.bind (.score likelihood) (.ret (.var (.tail .head))))
      innerSafe (value, input) =
      Space.Monad.Laws.embed (Grade.join .sfin .prob) (space ty)
        (Safe.Meaning.meaning (.bind (.score likelihood) (.ret (.var (.tail .head))))
          innerSafe (value, input)) from rfl,
    Safe.Meaning.bind_embed_everywhere (.score likelihood) (.ret (.var (.tail .head)))
      innerSafe scoreSafe retSafe (value, input)]
  have scoreRead : Safe.Meaning.meaning (.score likelihood) scoreSafe (value, input) =
      SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
        (SFinite.score (ENNReal.finite (Safe.Meaning.meaning likelihood likelihoodSafe (value, input)))) :=
    (Safe.Rules.score_apply likelihood scoreSafe likelihoodSafe (value, input)).trans
      (Space.Primitive.scoreValue_apply _)
  rw [show Space.Monad.Laws.embed .sfin (space .unit)
      (Safe.Meaning.meaning (.score likelihood) scoreSafe (value, input)) =
      Safe.Meaning.meaning (.score likelihood) scoreSafe (value, input) from rfl,
    scoreRead, SFinite.bind_map]
  have constCont :
      Hom.comp
        (Hom.comp (Space.Monad.Laws.embed .prob (space ty))
          (Hom.comp (Safe.Meaning.meaning (.ret (.var (.tail .head))) retSafe)
            (Space.pair (Hom.identity (space .unit))
              (Hom.constant (space .unit) (environment (ty :: context)) (value, input)))))
        (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ()) =
      Hom.constant (Space.terminal SFinite.realSource) (SFinite.object (space ty))
        (SFinite.pure (space ty) value) := by
    apply Hom.ext
    intro _
    change Space.Monad.Laws.embed .prob (space ty)
        (Safe.Meaning.meaning (.ret (.var (.tail .head))) retSafe ((), value, input)) = _
    rw [Safe.Rules.ret_everywhere_of _ retSafe (Safe.var _), Space.Laws.embed_unit,
      Safe.Values.var_apply]
    rfl
  rw [constCont, ← SFinite.scale_apply]
  rfl

/-- Scoring a safe proposal gives the likelihood itself as its exact scalar
density against the proposal's own law, at any context and any result type. -/
@[macro_inline, trust_claim] def conditionRefAt {proposal : Code context grade ty}
    (likelihood : Val (ty :: context) (.real .nonneg)) (likelihoodPure : Core.Pure likelihood)
    (proposalSafe : Safe proposal Set.univ) :
    Core.Law.LawAnswer (densityAt encode ty (programLaw encode proposal proposalSafe))
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) where
  exhibit := ⟨likelihood, likelihoodPure⟩
  holds := by
    have likelihoodSafe := Safe.of_pure likelihoodPure Set.univ
    have innerSafe : Safe (.bind (.score likelihood) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likelihoodSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let weight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (scalarWeight ⟨likelihood, likelihoodPure⟩)
        (Space.productMap (Hom.identity (space ty)) encode)
    refine ⟨_, weight, Core.Law.lawDenotation _ safe, fun x => ?_, fun _ _ => rfl⟩
    exact condition_law proposalSafe likelihoodSafe safe (encode x)

/-- Code density rule (`Density (do let x ← p; score w; return x) (law p)`):
delivers `pure w` directly without first-order context or result premises. -/
@[api rules, algorithm conditionRefRank, trust_claim] def conditionRefCodeAt
    {proposal : Code context grade ty} {likelihood : Val (ty :: context) (.real .nonneg)}
    (likelihoodPure : Core.Pure likelihood := by rfl)
    (proposalSafe : Safe proposal Set.univ := by assumption) :
    Core.Law.LawAnswer (densityCodeAt encode ty (programLaw encode proposal proposalSafe))
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) :=
  scalarToCode (conditionRefAt likelihood likelihoodPure proposalSafe)

/-- Chain rule for conditioning with scalar densities: scoring a draw whose
proposal has scalar density `d` against `reference` has scalar density `w * d`
against `reference`, at any context and any result type. -/
@[macro_inline, trust_claim] def conditionAt {proposal : Code context grade ty}
    {likelihood : Val (ty :: context) (.real .nonneg)}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (likelihoodPure : Core.Pure likelihood)
    (proposalAnswer : Core.Law.LawAnswer (densityAt encode ty reference) proposal) :
    Core.Law.LawAnswer (densityAt encode ty reference)
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) where
  exhibit :=
    ⟨ch% likelihood * proposalAnswer.exhibit.value, by
      simp [Core.Pure, Phrase.admitted, likelihoodPure, proposalAnswer.exhibit.executable]⟩
  holds := by
    obtain ⟨proposalSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff proposal proposalAnswer.target).mp proposalAnswer.denotation
    have likelihoodSafe := Safe.of_pure likelihoodPure Set.univ
    have innerSafe : Safe (.bind (.score likelihood) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likelihoodSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let likWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (scalarWeight ⟨likelihood, likelihoodPure⟩)
        (Space.productMap (Hom.identity (space ty)) encode)
    let prodWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (Space.pair likWeight proposalAnswer.witness)
    refine ⟨_, prodWeight, Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · have propSat := proposalAnswer.satisfaction x
      rw [denotes] at propSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning proposal proposalSafe (encode x)) = _ at propSat
      change Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty) _ = _
      rw [condition_law proposalSafe likelihoodSafe safe (encode x), propSat, SFinite.weight_weight]
      apply congrArg (fun w => SFinite.weight w (reference x))
      apply Hom.ext
      intro value
      exact ENNReal.mul_comm _ _
    · let propExh : Exact.Law.Continuous.Law.Scalar (ty :: context) := proposalAnswer.exhibit
      change ENNReal.finite (Safe.Meaning.meaning
          (.binary (.mul rfl) likelihood propExh.value) _ (value, encode x)) = _
      rw [Safe.Values.binary_apply (.mul rfl) likelihood propExh.value _
          likelihoodSafe propExh.safe (value, encode x)]
      show ENNReal.finite (NNReal.mul _ _) =
        ENNReal.mul (ENNReal.finite _) (Hom.apply proposalAnswer.witness (value, x))
      rw [← ENNReal.finite_mul_finite]
      exact congrArg (ENNReal.mul _) (proposalAnswer.realization x value)

/-- Chain rule for conditioning (`Density (do let x ← p; score w; return x) ref`):
evaluates `p`'s density code and multiplies by the pure score `w`, with no
first-order context or result premises. -/
@[api rules, algorithm conditionRank, trust_claim] def conditionCodeAt
    {proposal : Code context grade ty} {likelihood : Val (ty :: context) (.real .nonneg)}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (proposalAnswer : Core.Law.LawAnswer (densityCodeAt encode ty reference) proposal)
    (likelihoodPure : Core.Pure likelihood := by rfl) :
    Core.Law.LawAnswer (densityCodeAt encode ty reference)
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) where
  exhibit :=
    ch% do
      let density ← proposalAnswer.exhibit
      return likelihood * density
  holds := by
    obtain ⟨proposalSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff proposal proposalAnswer.target).mp proposalAnswer.denotation
    obtain ⟨codeSafe, realized⟩ := proposalAnswer.realization
    have likelihoodSafe := Safe.of_pure likelihoodPure Set.univ
    have innerSafe : Safe (.bind (.score likelihood) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likelihoodSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    have likWeakPure : Core.Pure (likelihood.weaken (.real .nonneg)) :=
      (Phrase.admitted_rename _ _).trans likelihoodPure
    have mulPure : Core.Pure
        (.binary (.mul rfl) (likelihood.weaken (.real .nonneg)) (.var .head) :
          Val (.real .nonneg :: ty :: context) (.real .nonneg)) :=
      Bool.and_eq_true_iff.mpr ⟨likWeakPure, rfl⟩
    have mulSafe := Safe.of_pure mulPure Set.univ
    have retMulSafe := Safe.ret mulSafe
    have exhibitSafe := Safe.Meaning.bind_safe proposalAnswer.exhibit _ codeSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retMulSafe)
    let likWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (scalarWeight ⟨likelihood, likelihoodPure⟩)
        (Space.productMap (Hom.identity (space ty)) encode)
    let prodWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (Space.pair likWeight proposalAnswer.witness)
    refine ⟨_, prodWeight, Core.Law.lawDenotation _ safe, fun x => ?_, exhibitSafe,
      fun x value => ?_⟩
    · have propSat := proposalAnswer.satisfaction x
      rw [denotes] at propSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning proposal proposalSafe (encode x)) = _ at propSat
      change Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty) _ = _
      rw [condition_law proposalSafe likelihoodSafe safe (encode x), propSat, SFinite.weight_weight]
      apply congrArg (fun w => SFinite.weight w (reference x))
      apply Hom.ext
      intro value
      exact ENNReal.mul_comm _ _
    · obtain ⟨weight, codeLaw, weightEq⟩ := realized x value
      refine ⟨NNReal.mul (Safe.Meaning.meaning likelihood likelihoodSafe (value, encode x)) weight,
        ?_, ?_⟩
      · apply SFinite.ofProbability_injective
        change Space.Monad.Laws.embed (Grade.join .prob .prob) (space (.real .nonneg))
            (Safe.Meaning.meaning _ exhibitSafe (value, encode x)) = _
        rw [Safe.Meaning.bind_embed_everywhere proposalAnswer.exhibit _ exhibitSafe codeSafe
            retMulSafe (value, encode x),
          codeLaw, Space.Laws.embed_unit, SFinite.pure_bind]
        change Space.Monad.Laws.embed .prob (space (.real .nonneg))
            (Safe.Meaning.meaning (.ret _) retMulSafe (weight, value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of _ retMulSafe mulSafe (weight, value, encode x),
          Safe.Values.binary_apply (.mul rfl) _ _ mulSafe (Safe.of_pure likWeakPure _)
            (Safe.var _) (weight, value, encode x),
          Safe.Meaning.weaken likelihood likelihoodSafe (Safe.of_pure likWeakPure _) weight
            (value, encode x),
          Safe.Values.var_apply]
        rfl
      · rw [← ENNReal.finite_mul_finite, weightEq]
        rfl

/-- Stripping a trailing `return x` leaves a scalar density unchanged, at any
context and any result type. -/
@[macro_inline, trust_claim] def bindReturnAt {program : Code context grade ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (answer : Core.Law.LawAnswer (densityAt encode ty reference) program) :
    Core.Law.LawAnswer (densityAt encode ty reference) (.bind program (.ret (.var .head))) where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨progSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    have retSafe : Safe (.ret (.var .head) : Code (ty :: context) .prob ty) Set.univ :=
      Safe.ret (Safe.var _)
    have safe := Safe.Meaning.bind_safe program _ progSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retSafe)
    refine ⟨_, answer.witness, Core.Law.lawDenotation _ safe, fun x => ?_, answer.realization⟩
    have same : Space.Monad.Laws.embed (Grade.join grade .prob) (space ty)
        (Safe.Meaning.meaning (.bind program (.ret (.var .head))) safe (encode x)) =
        Space.Monad.Laws.embed grade (space ty) (Safe.Meaning.meaning program progSafe (encode x)) := by
      rw [Safe.Meaning.bind_embed_everywhere program _ safe progSafe retSafe (encode x)]
      have contEq :
          Hom.comp (Space.Monad.Laws.embed .prob (space ty))
            (Hom.comp (Safe.Meaning.meaning (.ret (.var .head)) retSafe)
              (Space.pair (Hom.identity (space ty))
                (Hom.constant (space ty) (environment context) (encode x)))) =
          SFinite.unit (space ty) := by
        apply Hom.ext
        intro value
        change Space.Monad.Laws.embed .prob (space ty)
            (Safe.Meaning.meaning (.ret (.var .head)) retSafe (value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of _ retSafe (Safe.var _), Space.Laws.embed_unit,
          Safe.Values.var_apply]
        rfl
      rw [contEq, SFinite.bind_unit]
    have sat := answer.satisfaction x
    rw [denotes] at sat
    exact same.trans sat

/-- Code density rule stripping a trailing `return x` at any context and any
result type. -/
@[api rules, algorithm bindReturnRank, trust_claim] def bindReturnCodeAt
    {program : Code context grade ty} {reference : X.Carrier → SFinite.Law (space ty)}
    (answer : Core.Law.LawAnswer (densityCodeAt encode ty reference) program) :
    Core.Law.LawAnswer (densityCodeAt encode ty reference) (.bind program (.ret (.var .head))) where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨progSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    have retSafe : Safe (.ret (.var .head) : Code (ty :: context) .prob ty) Set.univ :=
      Safe.ret (Safe.var _)
    have safe := Safe.Meaning.bind_safe program _ progSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retSafe)
    refine ⟨_, answer.witness, Core.Law.lawDenotation _ safe, fun x => ?_, answer.realization⟩
    have same : Space.Monad.Laws.embed (Grade.join grade .prob) (space ty)
        (Safe.Meaning.meaning (.bind program (.ret (.var .head))) safe (encode x)) =
        Space.Monad.Laws.embed grade (space ty) (Safe.Meaning.meaning program progSafe (encode x)) := by
      rw [Safe.Meaning.bind_embed_everywhere program _ safe progSafe retSafe (encode x)]
      have contEq :
          Hom.comp (Space.Monad.Laws.embed .prob (space ty))
            (Hom.comp (Safe.Meaning.meaning (.ret (.var .head)) retSafe)
              (Space.pair (Hom.identity (space ty))
                (Hom.constant (space ty) (environment context) (encode x)))) =
          SFinite.unit (space ty) := by
        apply Hom.ext
        intro value
        change Space.Monad.Laws.embed .prob (space ty)
            (Safe.Meaning.meaning (.ret (.var .head)) retSafe (value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of _ retSafe (Safe.var _), Space.Laws.embed_unit,
          Safe.Values.var_apply]
        rfl
      rw [contEq, SFinite.bind_unit]
    have sat := answer.satisfaction x
    rw [denotes] at sat
    exact same.trans sat

end Condition

section Joint

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {first second : Ty} {left right : Grade}

private noncomputable def jointWeight
    (firstDensity : Hom (Space.product (space first) X) SFinite.weightSpace)
    (secondDensity : Hom (Space.product (space second) (Space.product (space first) X))
      SFinite.weightSpace) :
    Hom (Space.product (space (.product first second)) X) SFinite.weightSpace :=
  Hom.comp SFinite.weightMul
    (Space.pair
      (Hom.comp secondDensity
        (Space.pair
          (Hom.comp (Space.second (space first) (space second)) (Space.first _ _))
          (Space.pair
            (Hom.comp (Space.first (space first) (space second)) (Space.first _ _))
            (Space.second _ _))))
      (Hom.comp firstDensity
        (Space.pair
          (Hom.comp (Space.first (space first) (space second)) (Space.first _ _))
          (Space.second _ _))))

private theorem joint_law_eq {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    (firstSafe : Safe firstProgram Set.univ)
    (secondSafe : Safe secondProgram Set.univ)
    (safe : Safe (.bind firstProgram
      (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) Set.univ)
    {firstRef : SFinite.Law (space first)} {secondRef : SFinite.Law (space second)}
    {firstDensity : Hom (Space.product (space first) X) SFinite.weightSpace}
    {secondDensity : Hom (Space.product (space second) (Space.product (space first) X))
      SFinite.weightSpace}
    (x : X.Carrier)
    (firstSat : Space.Monad.Laws.embed left (space first)
        (Safe.Meaning.meaning firstProgram firstSafe (encode x)) =
      SFinite.weight (sectionWeight firstDensity x) firstRef)
    (secondSat : ∀ a : (space first).Carrier,
      Space.Monad.Laws.embed right (space second)
          (Safe.Meaning.meaning secondProgram secondSafe (a, encode x)) =
        SFinite.weight (sectionWeight secondDensity (a, x)) secondRef) :
    Space.Monad.Laws.embed (Grade.join left (Grade.join right .prob))
        (space (.product first second))
        (Safe.Meaning.meaning (.bind firstProgram
          (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) safe
          (encode x)) =
      SFinite.weight (sectionWeight (jointWeight firstDensity secondDensity) x)
        (SFinite.product (space first) (space second) (firstRef, secondRef)) := by
  have pairRetSafe : Safe (.ret (.pair (.var (.tail .head)) (.var .head)) :
      Code (second :: first :: context) .prob (.product first second)) Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
  have innerSafe : Safe (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))
      Set.univ :=
    Safe.Meaning.bind_safe secondProgram _ secondSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) pairRetSafe)
  rw [Safe.Meaning.bind_embed_everywhere firstProgram _ safe firstSafe innerSafe (encode x),
    firstSat, SFinite.bind_weight, SFinite.weight_apply, SFinite.product_bind]
  apply congrArg (SFinite.bind firstRef)
  apply Hom.ext
  intro a
  change SFinite.scale (space (.product first second))
      (sectionWeight firstDensity x a,
        Space.Monad.Laws.embed (Grade.join right .prob) (space (.product first second))
          (Safe.Meaning.meaning (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))
            innerSafe (a, encode x))) = _
  rw [Safe.Meaning.bind_embed_everywhere secondProgram _ innerSafe secondSafe pairRetSafe
      (a, encode x),
    secondSat a, SFinite.bind_weight, SFinite.scale_bind, SFinite.bindContext_apply]
  have scaleRef :
      SFinite.bind (SFinite.scale (space second) (sectionWeight firstDensity x a, secondRef))
        (Hom.comp (SFinite.scale (space (.product first second)))
          (Space.pair (sectionWeight secondDensity (a, x))
            (Hom.comp (Space.Monad.Laws.embed .prob (space (.product first second)))
              (Hom.comp (Safe.Meaning.meaning (.ret (.pair (.var (.tail .head)) (.var .head)))
                  pairRetSafe)
                (Space.pair (Hom.identity (space second))
                  (Hom.constant (space second) (environment (first :: context)) (a, encode x))))))) =
      SFinite.bind secondRef
        (Space.curry
          (Hom.comp (SFinite.weightedPoint (space (.product first second)))
            (Space.pair (sectionWeight (jointWeight firstDensity secondDensity) x)
              (Hom.identity (space (.product first second)))))
          a) := by
    rw [← SFinite.scale_bind, SFinite.scale_bind]
    apply SFinite.Law.ext
    rw [SFinite.bind_val, SFinite.bind_val, SFinite.scale_val, Measure.smul_bind]
    apply Measure.ext
    intro region measurable
    rw [Measure.smul_apply_measurable _ _ @measurable,
      Measure.bind_apply _ _ @measurable, Measure.bind_apply _ _ @measurable,
      ← Measure.lintegral_smul _ _ ((SFinite.toKernel _).measurable @measurable)]
    apply Measure.lintegral_congr
    intro b
    change ENNReal.mul (sectionWeight firstDensity x a)
        ((SFinite.scale (space (.product first second))
          (sectionWeight secondDensity (a, x) b,
            Space.Monad.Laws.embed .prob (space (.product first second))
              (Safe.Meaning.meaning (.ret (.pair (.var (.tail .head)) (.var .head)))
                pairRetSafe (b, a, encode x)))).val region) =
      (SFinite.weightedPoint (space (.product first second))
        (ENNReal.mul (sectionWeight secondDensity (a, x) b) (sectionWeight firstDensity x a),
          (a, b))).val region
    rw [Safe.Rules.ret_everywhere_of _ pairRetSafe (Safe.pair (Safe.var _) (Safe.var _)),
      Space.Laws.embed_unit, SFinite.scale_val, SFinite.pure_val, SFinite.weightedPoint_val,
      Measure.smul_apply_measurable _ _ @measurable, Measure.smul_apply_measurable _ _ @measurable,
      ← ENNReal.mul_assoc, ENNReal.mul_comm (sectionWeight firstDensity x a),
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  exact scaleRef

private theorem jointDensityCode_safe
    {firstCode : Code (first :: context) .prob (.real .nonneg)}
    {secondCode : Code (second :: first :: context) .prob (.real .nonneg)}
    (firstSafe : Safe firstCode Set.univ)
    (secondSafe : Safe secondCode Set.univ) :
    Safe (Densities.Joint.jointDensityCode firstCode secondCode) Set.univ := by
  refine Safe.Meaning.bind_safe _ _
    (Safe.ret (Safe.projectFirst (Safe.var _))) (Safe.safe_restrict _ (fun _ _ => trivial) ?_)
  refine Safe.Meaning.bind_safe _ _
    (Safe.rename firstCode _ firstSafe) (Safe.safe_restrict _ (fun _ _ => trivial) ?_)
  refine Safe.Meaning.bind_safe _ _
    (Safe.ret (Safe.var _)) (Safe.safe_restrict _ (fun _ _ => trivial) ?_)
  refine Safe.Meaning.bind_safe _ _
    (Safe.ret (Safe.projectSecond (Safe.var _))) (Safe.safe_restrict _ (fun _ _ => trivial) ?_)
  refine Safe.Meaning.bind_safe _ _
    (Safe.rename secondCode _ secondSafe) (Safe.safe_restrict _ (fun _ _ => trivial) ?_)
  exact Safe.ret (Safe.of_pure rfl _)

private theorem jointDensityCode_meaning
    {firstCode : Code (first :: context) .prob (.real .nonneg)}
    {secondCode : Code (second :: first :: context) .prob (.real .nonneg)}
    (firstSafe : Safe firstCode Set.univ)
    (secondSafe : Safe secondCode Set.univ)
    (codeSafe : Safe (Densities.Joint.jointDensityCode firstCode secondCode) Set.univ)
    (point : (space (.product first second)).Carrier)
    (input : (environment context).Carrier)
    {firstWeight secondWeight : (space (.real .nonneg)).Carrier}
    (firstLaw : Safe.Meaning.meaning firstCode firstSafe (point.1, input) =
      Space.Monad.Laws.unit .prob (space (.real .nonneg)) firstWeight)
    (secondLaw : Safe.Meaning.meaning secondCode secondSafe (point.2, point.1, input) =
      Space.Monad.Laws.unit .prob (space (.real .nonneg)) secondWeight) :
    Safe.Meaning.meaning (Densities.Joint.jointDensityCode firstCode secondCode) codeSafe
        (point, input) =
      Space.Monad.Laws.unit .prob (space (.real .nonneg)) (NNReal.mul secondWeight firstWeight) := by
  apply SFinite.ofProbability_injective
  have s1 : Safe (.ret (.projectFirst (.var .head)) :
      Code (.product first second :: context) .prob first) Set.univ :=
    Safe.ret (Safe.projectFirst (Safe.var _))
  have s2 : Safe (firstCode.rename (Renaming.lift (Renaming.weaken (.product first second))))
      Set.univ := Safe.rename firstCode _ firstSafe
  have s3 : Safe (.ret (.var (.tail .head)) :
      Code (.real .nonneg :: first :: .product first second :: context) .prob first)
      Set.univ := Safe.ret (Safe.var _)
  have s4 : Safe (.ret (.projectSecond (.var (.tail (.tail (.tail .head))))) :
      Code (first :: .real .nonneg :: first :: .product first second :: context) .prob second)
      Set.univ := Safe.ret (Safe.projectSecond (Safe.var _))
  have s5 : Safe (secondCode.rename (Renaming.lift (Renaming.lift
      (Densities.Joint.beneathThree (context := context) (bottom := .product first second)
        (middle := first) (top := .real .nonneg)))))
      Set.univ :=
    Safe.rename secondCode
      (Renaming.lift (Renaming.lift
        (Densities.Joint.beneathThree (context := context) (bottom := .product first second)
          (middle := first) (top := .real .nonneg))))
      secondSafe
  have s6 : Safe (.ret (.binary (.mul rfl) (.var .head) (.var (.tail (.tail (.tail .head))))) :
      Code (.real .nonneg :: second :: first :: .real .nonneg :: first ::
        .product first second :: context) .prob (.real .nonneg)) Set.univ :=
    Safe.ret (Safe.of_pure rfl _)
  have step5 : Safe (.bind _ _) Set.univ :=
    Safe.Meaning.bind_safe _ _ s5 (Safe.safe_restrict _ (fun _ _ => trivial) s6)
  have step4 : Safe (.bind _ _) Set.univ :=
    Safe.Meaning.bind_safe _ _ s4 (Safe.safe_restrict _ (fun _ _ => trivial) step5)
  have step3 : Safe (.bind _ _) Set.univ :=
    Safe.Meaning.bind_safe _ _ s3 (Safe.safe_restrict _ (fun _ _ => trivial) step4)
  have step2 : Safe (.bind _ _) Set.univ :=
    Safe.Meaning.bind_safe _ _ s2 (Safe.safe_restrict _ (fun _ _ => trivial) step3)
  have step1 : Safe (.bind _ _) Set.univ :=
    Safe.Meaning.bind_safe _ _ s1 (Safe.safe_restrict _ (fun _ _ => trivial) step2)
  change Space.Monad.Laws.embed (Grade.prob.join (Grade.prob.join (Grade.prob.join
      (Grade.prob.join (Grade.prob.join Grade.prob))))) (space (.real .nonneg))
      (Safe.Meaning.meaning (.bind _ _) step1 (point, input)) = _
  rw [Safe.Meaning.bind_embed_everywhere _ _ step1 s1 step2 (point, input),
    Safe.Rules.ret_everywhere_of _ s1 (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply,
    Space.Laws.embed_unit, SFinite.pure_bind]
  change Space.Monad.Laws.embed (Grade.prob.join (Grade.prob.join (Grade.prob.join
      (Grade.prob.join Grade.prob)))) (space (.real .nonneg))
      (Safe.Meaning.meaning (.bind _ _) step2 (point.1, point, input)) = _
  rw [Safe.Meaning.bind_embed_everywhere _ _ step2 s2 step3 (point.1, point, input)]
  have firstRenamed :
      Safe.Meaning.meaning (firstCode.rename (Renaming.lift (Renaming.weaken (.product first second))))
          s2 (point.1, point, input) =
        Space.Monad.Laws.unit .prob (space (.real .nonneg)) firstWeight :=
    (Safe.Meaning.rename_at firstCode firstSafe _ s2 (point.1, point, input) (point.1, input)
      fun v => by cases v <;> rfl).trans firstLaw
  rw [firstRenamed, Space.Laws.embed_unit, SFinite.pure_bind]
  change Space.Monad.Laws.embed (Grade.prob.join (Grade.prob.join (Grade.prob.join Grade.prob)))
      (space (.real .nonneg))
      (Safe.Meaning.meaning (.bind _ _) step3 (firstWeight, point.1, point, input)) = _
  rw [Safe.Meaning.bind_embed_everywhere _ _ step3 s3 step4 (firstWeight, point.1, point, input),
    Safe.Rules.ret_everywhere_of _ s3 (Safe.var _), Safe.Values.var_apply,
    Space.Laws.embed_unit, SFinite.pure_bind]
  change Space.Monad.Laws.embed (Grade.prob.join (Grade.prob.join Grade.prob))
      (space (.real .nonneg))
      (Safe.Meaning.meaning (.bind _ _) step4 (point.1, firstWeight, point.1, point, input)) = _
  rw [Safe.Meaning.bind_embed_everywhere _ _ step4 s4 step5
      (point.1, firstWeight, point.1, point, input),
    Safe.Rules.ret_everywhere_of _ s4 (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply,
    Space.Laws.embed_unit, SFinite.pure_bind]
  change Space.Monad.Laws.embed (Grade.prob.join Grade.prob) (space (.real .nonneg))
      (Safe.Meaning.meaning (.bind _ _) step5 (point.2, point.1, firstWeight, point.1, point, input)) = _
  rw [Safe.Meaning.bind_embed_everywhere _ _ step5 s5 s6
      (point.2, point.1, firstWeight, point.1, point, input)]
  have secondRenamed :
      Safe.Meaning.meaning
          (secondCode.rename (Renaming.lift (Renaming.lift
            (Densities.Joint.beneathThree (context := context) (bottom := .product first second)
              (middle := first) (top := .real .nonneg))))) s5
          (point.2, point.1, firstWeight, point.1, point, input) =
        Space.Monad.Laws.unit .prob (space (.real .nonneg)) secondWeight :=
    (Safe.Meaning.rename_at secondCode secondSafe _ s5
      (point.2, point.1, firstWeight, point.1, point, input) (point.2, point.1, input)
      fun v => by
        cases v with
        | head => rfl
        | tail v =>
            cases v with
            | head => rfl
            | tail v => rfl).trans secondLaw
  rw [secondRenamed, Space.Laws.embed_unit, SFinite.pure_bind]
  change Space.Monad.Laws.embed .prob (space (.real .nonneg))
      (Safe.Meaning.meaning _ s6
        (secondWeight, point.2, point.1, firstWeight, point.1, point, input)) = _
  rw [Safe.Rules.ret_everywhere_of _ s6 (Safe.of_pure rfl _), Space.Laws.embed_unit,
    Safe.Values.binary_apply (.mul rfl) _ _ _ (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- Dependent pair density against the QBS product of two reference laws, at
any context and any result types. -/
@[macro_inline, trust_claim] def jointCodeAt {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    {firstRef : X.Carrier → SFinite.Law (space first)}
    {secondRef : X.Carrier → SFinite.Law (space second)}
    (firstAnswer : Core.Law.LawAnswer (densityCodeAt encode first firstRef) firstProgram)
    (secondAnswer : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space first)) encode) second
        fun (point : (Space.product (space first) X).Carrier) => secondRef point.2)
      secondProgram) :
    Core.Law.LawAnswer
      (densityCodeAt encode (.product first second)
        fun x => SFinite.product (space first) (space second) (firstRef x, secondRef x))
      (.bind firstProgram
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) where
  exhibit := Densities.Joint.jointDensityCode firstAnswer.exhibit secondAnswer.exhibit
  holds := by
    obtain ⟨firstSafe, firstDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff firstProgram firstAnswer.target).mp firstAnswer.denotation
    obtain ⟨secondSafe, secondDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff secondProgram secondAnswer.target).mp secondAnswer.denotation
    obtain ⟨firstCodeSafe, firstRealized⟩ := firstAnswer.realization
    obtain ⟨secondCodeSafe, secondRealized⟩ := secondAnswer.realization
    have pairRetSafe : Safe (.ret (.pair (.var (.tail .head)) (.var .head)) :
        Code (second :: first :: context) .prob (.product first second)) Set.univ :=
      Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
    have innerSafe := Safe.Meaning.bind_safe secondProgram _ secondSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) pairRetSafe)
    have safe := Safe.Meaning.bind_safe firstProgram _ firstSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    have codeSafe := jointDensityCode_safe firstCodeSafe secondCodeSafe
    refine ⟨_, jointWeight firstAnswer.witness secondAnswer.witness,
      Core.Law.lawDenotation _ safe, fun x => ?_, codeSafe, fun x point => ?_⟩
    · have fSat := firstAnswer.satisfaction x
      rw [firstDenotes] at fSat
      refine joint_law_eq firstSafe secondSafe safe x fSat fun a => ?_
      have sSat := secondAnswer.satisfaction (a, x)
      rw [secondDenotes] at sSat
      exact sSat
    · obtain ⟨w1, law1, eq1⟩ := firstRealized x point.1
      obtain ⟨w2, law2, eq2⟩ := secondRealized (point.1, x) point.2
      refine ⟨NNReal.mul w2 w1,
        jointDensityCode_meaning firstCodeSafe secondCodeSafe codeSafe point (encode x) law1 law2,
        ?_⟩
      rw [← ENNReal.finite_mul_finite, eq1, eq2]
      rfl

/-- Product of two s-finite first-order carrier measures read as a QBS law
equals the QBS product of their laws. -/
@[trust_claim] theorem ofMeasure_prod {first second : Ty}
    (firstOrder : FirstOrder first) (secondOrder : FirstOrder second)
    (firstMeasure : Measure firstOrder.space) (firstFinite : Measure.SFinite firstMeasure)
    (secondMeasure : Measure secondOrder.space) (secondFinite : Measure.SFinite secondMeasure) :
    SFinite.product (space first) (space second)
        (ofMeasure firstOrder firstMeasure firstFinite,
          ofMeasure secondOrder secondMeasure secondFinite) =
      ofMeasure (.product firstOrder secondOrder)
        (Measure.prod firstMeasure secondMeasure secondFinite)
        (Measure.SFinite.prod firstFinite secondFinite) := by
  apply lawMeasure_injective .sfin (.product firstOrder secondOrder)
  rw [lawMeasure_ofMeasure]
  apply Measure.ext
  intro region measurable
  rw [lawMeasure_eq,
    Measure.map_apply _ _ (toAtomic_measurable (.product firstOrder secondOrder)) measurable,
    Measure.prod_apply firstMeasure secondMeasure secondFinite measurable]
  have prodEq : SFinite.product (space first) (space second)
      (ofMeasure firstOrder firstMeasure firstFinite,
        ofMeasure secondOrder secondMeasure secondFinite) =
      SFinite.bind (ofMeasure firstOrder firstMeasure firstFinite)
        (SFinite.bindContext
          (Hom.constant (space first) (SFinite.object (space second))
            (ofMeasure secondOrder secondMeasure secondFinite))
          (SFinite.unit (space (.product first second)))) := by
    rw [← SFinite.product_bind, SFinite.bind_unit]
  have preimageMeas : (space (.product first second)).toMeasurable.Measurable
      (Set.preimage (Ch.Meaning.Space.Comparison.toAtomic (.product firstOrder secondOrder)) region) :=
    toAtomic_measurable (.product firstOrder secondOrder) measurable
  rw [prodEq]
  change (SFinite.bind (ofMeasure firstOrder firstMeasure firstFinite) _).val _ = _
  rw [SFinite.bind_val, Measure.bind_apply _ _ @preimageMeas]
  let outerKernel : Hom (space first) (SFinite.object (space (.product first second))) :=
    SFinite.bindContext
      (Hom.constant (space first) (SFinite.object (space second))
        (ofMeasure secondOrder secondMeasure secondFinite))
      (SFinite.unit (space (.product first second)))
  have step1 := lintegral_embed firstOrder (grade := .sfin)
    (ofMeasure firstOrder firstMeasure firstFinite) outerKernel @preimageMeas
  refine step1.trans ?_
  rw [lawMeasure_ofMeasure]
  apply Measure.lintegral_congr
  intro a
  change (SFinite.bindContext
      (Hom.constant (space first) (SFinite.object (space second))
        (ofMeasure secondOrder secondMeasure secondFinite))
      (SFinite.unit (space (.product first second)))
      (Ch.Meaning.Space.Comparison.ofAtomic firstOrder a)).val
      (Set.preimage (Ch.Meaning.Space.Comparison.toAtomic (.product firstOrder secondOrder)) region) = _
  rw [SFinite.bindContext_apply, SFinite.bind_val, Measure.bind_apply _ _ @preimageMeas]
  let innerKernel : Hom (space second) (SFinite.object (space (.product first second))) :=
    Space.curry (SFinite.unit (space (.product first second)))
      (Ch.Meaning.Space.Comparison.ofAtomic firstOrder a)
  have step2 := lintegral_embed secondOrder (grade := .sfin)
    (ofMeasure secondOrder secondMeasure secondFinite) innerKernel @preimageMeas
  refine step2.trans ?_
  rw [lawMeasure_ofMeasure]
  have sliceMeas : secondOrder.space.Measurable (Set.preimage (fun value => (a, value)) region) :=
    (Probability.Measure.Space.pair_measurable
      (MeasurableMap.constant secondOrder.space firstOrder.space a)
      (MeasurableMap.identity secondOrder.space)) measurable
  have rhsInd : secondMeasure (Set.preimage (fun value => (a, value)) region) =
      Measure.lintegral secondMeasure
        (Measure.ennrealIndicator (Set.preimage (fun value => (a, value)) region)
          (fun _ => ENNReal.one)) := by
    rw [Measure.lintegral_indicator secondMeasure _ sliceMeas (fun _ => ENNReal.one),
      Measure.lintegral_const, ENNReal.one_mul, Measure.restrict_apply_univ]
  rw [rhsInd]
  apply Measure.lintegral_congr
  intro b
  show (SFinite.pure (space (.product first second))
      (Ch.Meaning.Space.Comparison.ofAtomic firstOrder a,
        Ch.Meaning.Space.Comparison.ofAtomic secondOrder b)).val
      (Set.preimage (Ch.Meaning.Space.Comparison.toAtomic (.product firstOrder secondOrder)) region) =
    Measure.ennrealIndicator (Set.preimage (fun value => (a, value)) region)
      (fun _ => ENNReal.one) b
  rw [SFinite.pure_val,
    ← Measure.map_apply _ _ (toAtomic_measurable (.product firstOrder secondOrder)) measurable,
    Measure.map_dirac]
  have atomEq : Ch.Meaning.Space.Comparison.toAtomic (.product firstOrder secondOrder)
      (Ch.Meaning.Space.Comparison.ofAtomic firstOrder a,
        Ch.Meaning.Space.Comparison.ofAtomic secondOrder b) = (a, b) :=
    Prod.ext (Ch.Meaning.Space.Comparison.toAtomic_ofAtomic firstOrder a)
      (Ch.Meaning.Space.Comparison.toAtomic_ofAtomic secondOrder b)
  rw [atomEq]
  classical
  by_cases mem : region (a, b)
  · rw [Measure.dirac_apply_of_mem _ _ measurable mem,
      Measure.ennrealIndicator_of_mem (region := Set.preimage (fun value => (a, value)) region) mem]
  · rw [Measure.dirac_apply_of_not_mem _ _ measurable mem,
      Measure.ennrealIndicator_of_not_mem (region := Set.preimage (fun value => (a, value)) region) mem]

/-- Code density rule for dependent pairs (`do let x ← p; let y ← q; return (x, y)`)
against any first-order stock product reference measure (including `ℝ × ℝ`),
without a first-order context premise. -/
@[api rules, algorithm jointProductRank, trust_claim] def jointProductCodeAt
    {firstOrder : FirstOrder first} {secondOrder : FirstOrder second}
    {firstMeasure : Measure firstOrder.space} {firstFinite : Measure.SFinite firstMeasure}
    {secondMeasure : Measure secondOrder.space} {secondFinite : Measure.SFinite secondMeasure}
    {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    (firstAnswer : Core.Law.LawAnswer
      (densityCodeAt encode first fun _ => ofMeasure firstOrder firstMeasure firstFinite)
      firstProgram)
    (secondAnswer : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space first)) encode) second
        fun _ => ofMeasure secondOrder secondMeasure secondFinite)
      secondProgram) :
    Core.Law.LawAnswer
      (densityCodeAt encode (.product first second)
        fun _ => ofMeasure (.product firstOrder secondOrder)
          (Measure.prod firstMeasure secondMeasure secondFinite)
          (Measure.SFinite.prod firstFinite secondFinite))
      (.bind firstProgram
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  Density.Law.congrRef
    (fun _ => ofMeasure_prod firstOrder secondOrder firstMeasure firstFinite secondMeasure secondFinite)
    (jointCodeAt firstAnswer secondAnswer)

end Joint

section Quotient

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {grade refGrade : Grade} {ty : Ty}

private theorem mul_div_cancel_nnreal {num den : NNReal} (nonzero : den ≠ NNReal.zero) :
    ENNReal.mul (ENNReal.finite den)
        (ENNReal.finite (NNReal.mul num (NNReal.div NNReal.one den))) =
      ENNReal.finite num := by
  have qEq : NNReal.mul num (NNReal.div NNReal.one den) = NNReal.div num den := by
    rw [← Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value num den]
    apply NNReal.ext
    rw [NNReal.toReal_div]
    exact NNReal.toReal_ofReal (Dedekind.div_nonnegative num.property den.property)
  rw [ENNReal.finite_mul_finite, qEq, NNReal.mul_div_cancel num nonzero]

/-- Divide two scalar densities against a common base reference law where the
denominator is everywhere nonzero, at any context and any result type. -/
@[macro_inline, trust_claim] def quotientAt {program : Code context grade ty}
    {refProgram : Code context refGrade ty}
    {baseRef : X.Carrier → SFinite.Law (space ty)}
    (numAnswer : Core.Law.LawAnswer (densityAt encode ty baseRef) program)
    (denAnswer : Core.Law.LawAnswer (densityAt encode ty baseRef) refProgram)
    (refSafe : Safe refProgram Set.univ)
    (nonzero : ∀ x value, denAnswer.exhibit.eval (value, encode x) ≠ NNReal.zero) :
    Core.Law.LawAnswer (densityAt encode ty (programLaw encode refProgram refSafe)) program where
  exhibit :=
    ⟨Code.weightQuotient numAnswer.exhibit.value Renaming.id denAnswer.exhibit.value,
      Code.weightQuotient_pure numAnswer.exhibit.executable denAnswer.exhibit.executable⟩
  holds := by
    obtain ⟨progSafe, numDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff program numAnswer.target).mp numAnswer.denotation
    obtain ⟨_, denDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff refProgram denAnswer.target).mp denAnswer.denotation
    let quotientScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) :=
      ⟨Code.weightQuotient numAnswer.exhibit.value Renaming.id denAnswer.exhibit.value,
        Code.weightQuotient_pure numAnswer.exhibit.executable denAnswer.exhibit.executable⟩
    let qWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (scalarWeight quotientScalar) (Space.productMap (Hom.identity (space ty)) encode)
    refine ⟨_, qWeight, Core.Law.lawDenotation program progSafe, fun x => ?_, fun _ _ => rfl⟩
    have numSat := numAnswer.satisfaction x
    have denSat := denAnswer.satisfaction x
    rw [numDenotes] at numSat
    rw [denDenotes] at denSat
    change Space.Monad.Laws.embed grade (space ty)
        (Safe.Meaning.meaning program progSafe (encode x)) = _ at numSat
    change Space.Monad.Laws.embed grade (space ty) (Safe.Meaning.meaning program progSafe (encode x)) = _
    rw [numSat, show programLaw encode refProgram refSafe x =
        SFinite.weight (sectionWeight denAnswer.witness x) (baseRef x) from denSat,
      SFinite.weight_weight]
    apply congrArg (fun w => SFinite.weight w (baseRef x))
    apply Hom.ext
    intro value
    change Hom.apply numAnswer.witness (value, x) =
      ENNReal.mul (Hom.apply denAnswer.witness (value, x))
        (ENNReal.finite (quotientScalar.eval (value, encode x)))
    have evalEq : quotientScalar.eval (value, encode x) =
        NNReal.mul (numAnswer.exhibit.eval (value, encode x))
          (NNReal.div NNReal.one (denAnswer.exhibit.eval (value, encode x))) :=
      Safe.WeightQuotient.meaning_mul numAnswer.exhibit.value Renaming.id denAnswer.exhibit.value
        quotientScalar.safe numAnswer.exhibit.safe denAnswer.exhibit.safe
        (value, encode x) (value, encode x) fun _ => rfl
    rw [evalEq, ← numAnswer.realization x value, ← denAnswer.realization x value]
    exact (mul_div_cancel_nnreal (nonzero x value)).symm

/-- Divide two code densities against a common base reference law where the
denominator is everywhere nonzero, at any context and any result type. -/
@[macro_inline, trust_claim] def quotientCodeAt {program : Code context grade ty}
    {refProgram : Code context refGrade ty}
    {baseRef : X.Carrier → SFinite.Law (space ty)}
    (numAnswer : Core.Law.LawAnswer (densityCodeAt encode ty baseRef) program)
    (denAnswer : Core.Law.LawAnswer (densityCodeAt encode ty baseRef) refProgram)
    (refSafe : Safe refProgram Set.univ)
    (nonzero : ∀ x value, Hom.apply denAnswer.witness (value, x) ≠ ENNReal.zero) :
    Core.Law.LawAnswer (densityCodeAt encode ty (programLaw encode refProgram refSafe)) program where
  exhibit :=
    let denominator := denAnswer.exhibit
    ch% do
      let numerator ← numAnswer.exhibit
      let divisor ← denominator
      return Code.weightQuotient numerator Renaming.id divisor
  holds := by
    obtain ⟨progSafe, numDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff program numAnswer.target).mp numAnswer.denotation
    obtain ⟨_, denDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff refProgram denAnswer.target).mp denAnswer.denotation
    obtain ⟨numCodeSafe, numRealized⟩ := numAnswer.realization
    obtain ⟨denCodeSafe, denRealized⟩ := denAnswer.realization
    let numExh : Code (ty :: context) .prob (.real .nonneg) := numAnswer.exhibit
    let denExh : Code (ty :: context) .prob (.real .nonneg) := denAnswer.exhibit
    have denWeakSafe : Safe (denExh.weaken (.real .nonneg)) Set.univ :=
      Safe.rename denExh (Renaming.weaken (.real .nonneg)) denCodeSafe
    have quotValSafe : Safe (Code.weightQuotient (.var (.tail .head)) Renaming.id (.var .head) :
        Val (.real .nonneg :: .real .nonneg :: ty :: context) (.real .nonneg)) Set.univ :=
      Safe.WeightQuotient.safe (Safe.var _) (Safe.var _)
    have retDivSafe : Safe (.ret (Code.weightQuotient (.var (.tail .head)) Renaming.id (.var .head)) :
        Code (.real .nonneg :: .real .nonneg :: ty :: context) .prob (.real .nonneg))
        Set.univ :=
      Safe.ret quotValSafe
    have innerSafe : Safe (.bind (denExh.weaken (.real .nonneg))
        (.ret (Code.weightQuotient (.var (.tail .head)) Renaming.id (.var .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ denWeakSafe
        (Safe.safe_restrict _ (fun _ _ => trivial) retDivSafe)
    have exhibitSafe : Safe (.bind numExh (.bind (denExh.weaken (.real .nonneg))
        (.ret (Code.weightQuotient (.var (.tail .head)) Renaming.id (.var .head))))) Set.univ :=
      Safe.Meaning.bind_safe _ _ numCodeSafe
        (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let qFun : (Space.product (space ty) X).Carrier → ENNReal := fun pair =>
      ENNReal.ofReal (Dedekind.div (Hom.apply numAnswer.witness pair).toReal
        (Hom.apply denAnswer.witness pair).toReal)
    have qMeas : ENNRealMeasurable (Space.product (space ty) X).toMeasurable qFun :=
      Measure.Real.ofReal_measurable.comp
        (Measure.Real.measurable_div
          (MeasurableMap.comp Measure.Real.toReal_measurable
            (SFinite.weight_measurable numAnswer.witness).measurableMap)
          (MeasurableMap.comp Measure.Real.toReal_measurable
            (SFinite.weight_measurable denAnswer.witness).measurableMap))
    let qWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      { toFun := qFun
        map_random := fun accepted =>
          (qMeas.comp (Space.random_measurable accepted)).measurableMap }
    refine ⟨_, qWeight, Core.Law.lawDenotation program progSafe, fun x => ?_, exhibitSafe,
      fun x value => ?_⟩
    · have numSat := numAnswer.satisfaction x
      have denSat := denAnswer.satisfaction x
      rw [numDenotes] at numSat
      rw [denDenotes] at denSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning program progSafe (encode x)) = _ at numSat
      change Space.Monad.Laws.embed grade (space ty) (Safe.Meaning.meaning program progSafe (encode x)) = _
      rw [numSat, show programLaw encode refProgram refSafe x =
          SFinite.weight (sectionWeight denAnswer.witness x) (baseRef x) from denSat,
        SFinite.weight_weight]
      apply congrArg (fun w => SFinite.weight w (baseRef x))
      apply Hom.ext
      intro value
      obtain ⟨wNum, _, eqNum⟩ := numRealized x value
      obtain ⟨wDen, _, eqDen⟩ := denRealized x value
      have wDenNe : wDen ≠ NNReal.zero := fun z =>
        nonzero x value (eqDen.symm.trans (by rw [z]; rfl))
      change Hom.apply numAnswer.witness (value, x) =
        ENNReal.mul (Hom.apply denAnswer.witness (value, x))
          (ENNReal.ofReal (Dedekind.div (Hom.apply numAnswer.witness (value, x)).toReal
            (Hom.apply denAnswer.witness (value, x)).toReal))
      rw [← eqNum, ← eqDen]
      have qEq : ENNReal.ofReal (Dedekind.div (NNReal.toReal wNum) (NNReal.toReal wDen)) =
          ENNReal.finite (NNReal.mul wNum (NNReal.div NNReal.one wDen)) :=
        congrArg ENNReal.finite (Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value wNum wDen)
      change ENNReal.finite wNum =
        ENNReal.mul (ENNReal.finite wDen)
          (ENNReal.ofReal (Dedekind.div (NNReal.toReal wNum) (NNReal.toReal wDen)))
      rw [qEq]
      exact (mul_div_cancel_nnreal wDenNe).symm
    · obtain ⟨wNum, lawNum, eqNum⟩ := numRealized x value
      obtain ⟨wDen, lawDen, eqDen⟩ := denRealized x value
      refine ⟨NNReal.mul wNum (NNReal.div NNReal.one wDen), ?_, ?_⟩
      · apply SFinite.ofProbability_injective
        change Space.Monad.Laws.embed (Grade.prob.join (Grade.prob.join Grade.prob))
            (space (.real .nonneg))
            (Safe.Meaning.meaning (.bind numExh _) exhibitSafe (value, encode x)) = _
        rw [Safe.Meaning.bind_embed_everywhere numExh _ exhibitSafe numCodeSafe innerSafe
            (value, encode x),
          lawNum, Space.Laws.embed_unit, SFinite.pure_bind]
        change Space.Monad.Laws.embed (Grade.prob.join Grade.prob) (space (.real .nonneg))
            (Safe.Meaning.meaning (.bind (denExh.weaken (.real .nonneg)) _) innerSafe
              (wNum, value, encode x)) = _
        rw [Safe.Meaning.bind_embed_everywhere (denExh.weaken (.real .nonneg)) _ innerSafe
            denWeakSafe retDivSafe (wNum, value, encode x),
          Safe.Meaning.weaken denExh denCodeSafe denWeakSafe wNum (value, encode x),
          lawDen, Space.Laws.embed_unit, SFinite.pure_bind]
        change Space.Monad.Laws.embed .prob (space (.real .nonneg))
            (Safe.Meaning.meaning _ retDivSafe (wDen, wNum, value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of _ retDivSafe quotValSafe (wDen, wNum, value, encode x),
          Safe.WeightQuotient.meaning_mul (.var (.tail .head)) Renaming.id (.var .head)
            quotValSafe (Safe.var _) (Safe.var _) (wDen, wNum, value, encode x)
            (wDen, wNum, value, encode x) fun _ => rfl,
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
      · change ENNReal.finite (NNReal.mul wNum (NNReal.div NNReal.one wDen)) =
          ENNReal.ofReal (Dedekind.div (Hom.apply numAnswer.witness (value, x)).toReal
            (Hom.apply denAnswer.witness (value, x)).toReal)
        rw [← eqNum, ← eqDen, ← Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value wNum wDen]
        rfl

end Quotient

section Bind

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {first ty : Ty} {left right : Grade}

/-- Fubini marginalization of a continuation density against a prefix law, at
any context and any result types without first-order premises. -/
@[trust_claim] theorem bind_weight_comm {prefixLaw : SFinite.Law (space first)}
    {ref : SFinite.Law (space ty)}
    (density : Hom (Space.product (space ty) (space first)) SFinite.weightSpace) :
    SFinite.bind prefixLaw
        (Hom.comp (SFinite.weightValue (space ty))
          (Space.pair
            (Space.curry (Hom.comp density (Space.swap (space first) (space ty))))
            (Hom.constant (space first) (SFinite.object (space ty)) ref))) =
      SFinite.weight
        (Hom.comp (SFinite.integral (space first))
          (Space.pair (Space.curry density)
            (Hom.constant (space ty) (SFinite.object (space first)) prefixLaw)))
        ref := by
  have lhsEq :
      SFinite.bind prefixLaw
          (Hom.comp (SFinite.weightValue (space ty))
            (Space.pair
              (Space.curry (Hom.comp density (Space.swap (space first) (space ty))))
              (Hom.constant (space first) (SFinite.object (space ty)) ref))) =
        SFinite.bind prefixLaw
          (SFinite.bindContext
            (Hom.constant (space first) (SFinite.object (space ty)) ref)
            (Hom.comp (SFinite.weightedPoint (space ty))
              (Space.pair
                (Hom.comp density (Space.swap (space first) (space ty)))
                (Space.second (space first) (space ty))))) := by
    apply congrArg (SFinite.bind prefixLaw)
    apply Hom.ext
    intro a
    change SFinite.weightValue (space ty) (_, ref) = _
    rw [SFinite.weightValue_apply, SFinite.weight_apply, SFinite.bindContext_apply]
    rfl
  rw [lhsEq, SFinite.bind_comm]
  apply SFinite.Law.ext
  rw [SFinite.bind_val, SFinite.weight_val]
  apply Measure.ext
  intro region measurable
  rw [Measure.bind_apply _ _ @measurable, Measure.withDensity_apply _ _ @measurable,
    ← Measure.lintegral_indicator _ _ @measurable]
  apply Measure.lintegral_congr
  intro y
  change (SFinite.bindContext (Hom.constant (space ty) (SFinite.object (space first)) prefixLaw)
      _ y).val region = _
  rw [SFinite.bindContext_apply, SFinite.bind_val, Measure.bind_apply _ _ @measurable]
  classical
  by_cases mem : region y
  · rw [Measure.ennrealIndicator_of_mem mem]
    change Measure.lintegral prefixLaw.val _ = SFinite.integral (space first) (Space.curry density y, prefixLaw)
    rw [SFinite.integral_apply]
    apply Measure.lintegral_congr
    intro a
    change (SFinite.weightedPoint (space ty) (density (y, a), y)).val region = density (y, a)
    rw [SFinite.weightedPoint_val, Measure.smul_apply_measurable _ _ @measurable,
      Measure.dirac_apply_of_mem _ _ @measurable mem, ENNReal.mul_one]
  · rw [Measure.ennrealIndicator_of_not_mem mem]
    have zeroFn :
        (fun a : (space first).Carrier =>
          (SFinite.weightedPoint (space ty) (density (y, a), y)).val region) =
        fun _ => ENNReal.zero := by
      funext a
      rw [SFinite.weightedPoint_val, Measure.smul_apply_measurable _ _ @measurable,
        Measure.dirac_apply_of_not_mem _ _ @measurable mem, ENNReal.mul_zero]
    exact (congrArg (Measure.lintegral prefixLaw.val) zeroFn).trans
      (Measure.lintegral_zero prefixLaw.val)

/-- Law-level Bind-D: marginalize a continuation's QBS density against a safe
prefix using a pure scalar realizing the prefix integral, without first-order
context or result premises. -/
@[macro_inline, trust_claim] def densityBindAt {program : Code context left first}
    {body : Code (first :: context) right ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (programSafe : Safe program Set.univ)
    (next : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space first)) encode) ty
        fun (point : (Space.product (space first) X).Carrier) => reference point.2)
      body)
    (marginal : Exact.Law.Continuous.Law.Scalar (ty :: context))
    (realizes : ∀ x y,
      ENNReal.finite (marginal.eval (y, encode x)) =
        Measure.lintegral
          (Space.Monad.Laws.embed left (space first)
            (Safe.Meaning.meaning program programSafe (encode x))).val
          (fun a => Hom.apply next.witness (y, (a, x)))) :
    Core.Law.LawAnswer (densityAt encode ty reference) (.bind program body) where
  exhibit := marginal
  holds := by
    obtain ⟨bodySafe, bodyDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff body next.target).mp next.denotation
    have safe := Safe.Meaning.bind_safe program body programSafe
      (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    let weight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (scalarWeight marginal) (Space.productMap (Hom.identity (space ty)) encode)
    refine ⟨_, weight, Core.Law.lawDenotation _ safe, fun x => ?_, fun _ _ => rfl⟩
    change Space.Monad.Laws.embed (Grade.join left right) (space ty)
        (Safe.Meaning.meaning (.bind program body) safe (encode x)) = _
    rw [Safe.Meaning.bind_embed_everywhere program body safe programSafe bodySafe (encode x)]
    let slice : Hom (Space.product (space ty) (space first)) SFinite.weightSpace :=
      Hom.comp next.witness
        (Space.pair (Space.first _ _)
          (Space.pair (Space.second _ _)
            (Hom.constant (Space.product (space ty) (space first)) X x)))
    have bodyEq :
        Hom.comp (Space.Monad.Laws.embed right (space ty))
          (Hom.comp (Safe.Meaning.meaning body bodySafe)
            (Space.pair (Hom.identity (space first))
              (Hom.constant (space first) (environment context) (encode x)))) =
        Hom.comp (SFinite.weightValue (space ty))
          (Space.pair
            (Space.curry (Hom.comp slice (Space.swap (space first) (space ty))))
            (Hom.constant (space first) (SFinite.object (space ty)) (reference x))) := by
      apply Hom.ext
      intro a
      have sat := next.satisfaction (a, x)
      rw [bodyDenotes] at sat
      exact sat.trans (SFinite.weightValue_apply _ _).symm
    rw [bodyEq, bind_weight_comm slice]
    apply congrArg (fun w => SFinite.weight w (reference x))
    apply Hom.ext
    intro y
    exact (SFinite.integral_apply (Space.curry slice y) _).trans (realizes x y).symm

/-- Code form of law-level Bind-D, wrapping the marginal scalar as deterministic
probability code. -/
@[macro_inline, trust_claim] def densityBindCodeAt {program : Code context left first}
    {body : Code (first :: context) right ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (programSafe : Safe program Set.univ)
    (next : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space first)) encode) ty
        fun (point : (Space.product (space first) X).Carrier) => reference point.2)
      body)
    (marginal : Exact.Law.Continuous.Law.Scalar (ty :: context))
    (realizes : ∀ x y,
      ENNReal.finite (marginal.eval (y, encode x)) =
        Measure.lintegral
          (Space.Monad.Laws.embed left (space first)
            (Safe.Meaning.meaning program programSafe (encode x))).val
          (fun a => Hom.apply next.witness (y, (a, x)))) :
    Core.Law.LawAnswer (densityCodeAt encode ty reference) (.bind program body) :=
  scalarToCode (densityBindAt programSafe next marginal realizes)

end Bind

end RePPL.Inference.Density.Combinators
