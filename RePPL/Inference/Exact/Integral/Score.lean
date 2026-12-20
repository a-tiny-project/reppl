module

public import RePPL.Inference.Core.ProgramRewrite
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Exact.Encoded.Observable
public import RePPL.Ch.Meaning.Law
public import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Law
open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)
open Law.Continuous.Law (Scalar IntegralAnswer)
open Core (ProgramRewrite)

variable {Γ : Ctx} {A B : Ty} {g h : Grade}

@[implicit_reducible] def scoreBy (model : Code Γ g A) (weight : Val (A :: Γ) (.real .nonneg)) :
    Code Γ .sfin .unit :=
  match g, model with
  | .prob, model => ch% do
    let value ← model
    score weight
  | .sfin, model => ch% do
    let value ← model
    score weight

namespace Score

theorem safe {model : Code Γ g A} {weight : Val (A :: Γ) (.real .nonneg)}
    (modelSafe : Safe model Measure.Set.univ) (weightSafe : Safe weight Measure.Set.univ) :
    Safe (scoreBy model weight) Measure.Set.univ := by
  cases g <;> exact Safe.bind modelSafe (Safe.score weightSafe)

theorem mass {model : Code Γ g A} {weight : Val (A :: Γ) (.real .nonneg)}
    (modelSafe : Safe model Measure.Set.univ) (weightSafe : Safe weight Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    SFinite.mass _ (law (scoreBy model weight) (safe modelSafe weightSafe) input) =
      Measure.lintegral (law model modelSafe input).val fun value =>
        ENNReal.finite (Safe.Meaning.meaning weight weightSafe (value, input)) := by
  have same : law (scoreBy model weight) (safe modelSafe weightSafe) =
      law (.bind model (.score weight)) (Safe.bind modelSafe (Safe.score weightSafe)) := by
    cases g <;> rfl
  rw [same, law_bind model _ _ modelSafe (Safe.score weightSafe) input, SFinite.mass_bind]
  apply congrArg (Measure.lintegral _)
  funext value
  change SFinite.mass _ (law (.score weight) _ (value, input)) = _
  rw [law_score weight _ weightSafe, SFinite.mass_scale, SFinite.mass_pure, ENNReal.mul_one]

theorem unit_ext {left right : SFinite.Law (space .unit)}
    (same : SFinite.mass _ left = SFinite.mass _ right) : left = right := by
  classical
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro region _
  by_cases member : region ()
  · have full : region = Measure.Set.univ := by
      apply Measure.Set.ext
      intro point
      cases point
      exact ⟨fun _ => trivial, fun _ => member⟩
    rw [full]
    exact same
  · have empty : region = Measure.Set.empty := by
      apply Measure.Set.ext
      intro point
      cases point
      exact ⟨fun present => member present, False.elim⟩
    rw [empty, Measure.Measure.empty_apply, Measure.Measure.empty_apply]

end Score

open Encoded.Observable

/-- Run `model`, score the nonnegative observable at its result and discard
the result. The mass of this unit-valued measure is the unnormalized
integral of the observable. A rewrite of this program preserves that question
and may discard information needed to sample the original result. -/
@[api extending] def scoreResult (model : Code Γ g A) (test : Val [A] (.real .nonneg)) :
    Code Γ .sfin .unit :=
  scoreBy model (testIn test Γ)

namespace Score

variable {model : Code Γ g A} {test : Val [A] (.real .nonneg)}

@[safe_rule] theorem testInSafe (testSafe : Safe test Measure.Set.univ) :
    Safe (testIn test Γ) Measure.Set.univ :=
  Safe.rename test testRenaming testSafe

@[safe_rule] theorem resultSafe (modelSafe : Safe model Measure.Set.univ)
    (testSafe : Safe test Measure.Set.univ) :
    Safe (scoreResult model test) Measure.Set.univ :=
  safe modelSafe (testInSafe testSafe)

@[trust_claim] theorem resultMass (modelSafe : Safe model Measure.Set.univ) (pure : Pure test)
    (input : (environment Γ).Carrier) :
    SFinite.mass _ (law (scoreResult model test) (resultSafe modelSafe (Safe.of_pure pure _)) input) =
      Measure.lintegral (law model modelSafe input).val (lawIntegrand test pure) := by
  refine (mass modelSafe (Safe.of_pure (testIn_pure pure) _) input).trans ?_
  apply congrArg (Measure.lintegral _)
  funext value
  have rename := Safe.Meaning.rename test (Safe.of_pure pure _)
    (testRenaming (ty := A) (context := Γ))
  exact congrArg ENNReal.finite (congrArg (fun f => f (value, input)) rename)

theorem refines {j : Grade} {start : Code Γ h B} {continuation : Code (B :: Γ) j A}
    (modelSafe : Safe model Measure.Set.univ) (pure : Pure test)
    (firstSafe : Safe start Measure.Set.univ) (nextSafe : Safe continuation Measure.Set.univ)
    (same : ∀ input, law model modelSafe input =
      law (.bind start continuation) (Safe.bind firstSafe nextSafe) input)
    {weight : Val (B :: Γ) (.real .nonneg)} (weightSafe : Safe weight Measure.Set.univ)
    (means : ∀ state, ENNReal.finite (Safe.Meaning.meaning weight weightSafe state) =
      Measure.lintegral (law continuation nextSafe state).val (lawIntegrand test pure)) :
    Rewrite.LawRefines (scoreResult model test) (scoreBy start weight) := by
  refine Rewrite.LawRefines.of_meaning_eq (resultSafe modelSafe (Safe.of_pure pure _))
    (safe firstSafe weightSafe) (Hom.ext fun input => unit_ext ?_)
  refine (mass firstSafe weightSafe input).trans (Eq.trans ?_ (resultMass modelSafe pure input).symm)
  rw [same input, law_bind _ _ _ firstSafe nextSafe, SFinite.bind_val,
    Measure.Measure.lintegral_bind _ _ (lawIntegrand_measurable test pure)]
  apply congrArg (Measure.lintegral _)
  funext state
  exact means (state, input)

end Score

variable {X : Core.Law.QSpace} {encode : Hom X (environment (B :: Γ))}
  {first : Code Γ g B} {next : Code (B :: Γ) h A} {test : Val [A] (.real .nonneg)}
  {pure : Pure test}

/-- If `model` starts with one draw and continues with a block, an
`Integral` of the block gives a score for the first draw. In a
`ProgramRewrite (scoreResult model test)`, `integrateAfter answer` keeps the
first draw and scores the scalar delivered by `answer`. The encoding must
cover every input to the block. The usual closed encoding and the identity
encoding satisfy this automatically. -/
@[api extending, reducible, macro_inline, trust_claim] def integrateAfter
    (answer : IntegralAnswer encode next (lawIntegrand test pure))
    (firstSafe : Safe first Measure.Set.univ := by safe)
    (covers : ∀ state, ∃ x, encode x = state := by
      first
      | exact RePPL.Inference.Exact.Encoded.closed_covers _ (Probability.QuasiBorel.Hom.identity _)
      | exact fun state => ⟨state, rfl⟩
      | fail "supply a proof that the integral covers every input to the continuation") :
    ProgramRewrite (scoreResult (.bind first next) test) where
  val := scoreBy first answer.exhibit.value
  property := by
    obtain ⟨nextSafe, _⟩ := (Core.Law.sem_churchLaw_iff next _).mp answer.denotation
    exact Score.refines (Safe.bind firstSafe nextSafe) pure firstSafe nextSafe (fun _ => rfl)
      answer.exhibit.safe fun state => by
        obtain ⟨x, rfl⟩ := covers state
        exact Law.Continuous.Law.IntegralAnswer.integral answer nextSafe x

end RePPL.Inference.Exact
