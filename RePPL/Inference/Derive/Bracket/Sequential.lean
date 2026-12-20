module

public import RePPL.Inference.Derive.Bracket.Likelihood
public import Probability.QuasiBorel.SFinite.Mass.Monad
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Mass of a sequential model from its likelihood bounds.

A model that interleaves draws and scores, `x ← p; score L₁; y ← q x; score
L₂; …`, has evidence `Z = ∫ p(dx) L₁(x) ∫ q(x, dy) L₂(x, y) ⋯`. When each
`Lᵢ` is positive and at most a ceiling `Bᵢ` that reads no draw, `0 < Z ≤ ∏ Bᵢ`.
The proof is monotonicity at each bind: the integral of a continuation whose
mass is at most `B` against a source of mass at most `A` is at most `A · B`,
and it is positive when the source charges something and the continuation is
positive everywhere.

`MassCeiling program ceiling` states both bounds for every interpretation of
`program` at every input. Its laws follow the program's constructors: a
probability has ceiling one, a positive score bounded by a ceiling has that
ceiling, and a bind multiplies its parts' ceilings when the continuation's
reads no draw (`MassCeiling.bind`). A ceiling found beneath binders `drawn`
is a function of the scope below them, read through `beneath drawn`, so the
bind law's side condition holds by the shape of the term.

`closeSequential` reads the program's bind chain at reducible transparency,
after the conditioning rule found no conditioning. Each score is a positive
call whose registered `CeilingFact` must read no draw at the call:
`CeilingFact.call_bound_beneath` lowers the ceiling through every binder
above the program's scope, as `CeilingFact.call_bound` does through one. The
walk is linear and stops at the first constructor it does not read.
-/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Bracket.Sequential

open Lean Meta Elab Tactic
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open Meaning.Safe.Meaning (meaning)

variable {context : Ctx}

/-! ### Beneath binders -/

/-- The environment below the binders `drawn`. -/
def dropAll :
    (drawn : List Ty) →
      (Meaning.Space.Types.environment (drawn ++ context)).Carrier →
      (Meaning.Space.Types.environment context).Carrier
  | [], input => input
  | _ :: rest, input => dropAll rest input.2

/-- A function of the scope below `drawn`, read beneath them. -/
def beneath {α : Type} (drawn : List Ty)
    (function : (Meaning.Space.Types.environment context).Carrier → α) :
    (Meaning.Space.Types.environment (drawn ++ context)).Carrier → α :=
  fun input => function (dropAll drawn input)

/-- Moving beneath binders keeps a phrase's purity. -/
@[trust_claim] theorem weakenAll_admitted {judgment : Judgment} (drawn : List Ty)
    (phrase : Phrase context judgment) :
    (Likelihood.weakenAll drawn phrase).admitted = phrase.admitted := by
  induction drawn with
  | nil => rfl
  | cons bound rest step =>
      exact (Phrase.admitted_rename (Likelihood.weakenAll rest phrase)
          (Renaming.weaken bound)).trans
        step

/-- Moving beneath binders commutes with substitution. -/
@[trust_claim] theorem weakenAll_subst {Δ : Ctx} {judgment : Judgment} (drawn : List Ty)
    (phrase : Phrase Δ judgment) (substitution : Substitution Δ context) :
    Likelihood.weakenAll drawn (phrase.subst substitution) =
      phrase.subst (fun boundVar => Likelihood.weakenAll drawn (substitution boundVar)) := by
  induction drawn with
  | nil => rfl
  | cons bound rest step =>
      change (Likelihood.weakenAll rest (phrase.subst substitution)).rename (Renaming.weaken bound) = _
      rw [step, Phrase.rename_subst]
      rfl

/-! ### Ceilings beneath binders -/

/-- At a call beneath the binders `drawn`, a ceiling that unfolds to a peak
called at values of the scope below them is that call, moved beneath. -/
@[trust_claim] theorem _root_.RePPL.Inference.Density.Likelihood.CeilingFact.call_eq_beneath {Δ Δg : Ctx}
    {ceiling : Δ ⊢ ℝ>0} {peak : Δg ⊢ ℝ>0} {inner : Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (drawn : List Ty)
    (call : Substitution Δ (drawn ++ context)) (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = Likelihood.weakenAll drawn (outer boundVar)) :
    ceiling.subst call = Likelihood.weakenAll drawn (peak.subst outer) := by
  rw [unfolds, Phrase.subst_comp, weakenAll_subst]
  congr 1
  funext τ boundVar
  exact reads boundVar

/-- The peak called at the values below the binders is pure, since the ceiling
is. -/
@[trust_claim] theorem _root_.RePPL.Inference.Density.Likelihood.CeilingFact.call_pure_beneath
    {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0} (fact : Density.Likelihood.CeilingFact value ceiling)
    {peak : Δg ⊢ ℝ>0} {inner : Substitution Δg Δ} (unfolds : ceiling = peak.subst inner)
    (drawn : List Ty) (call : Substitution Δ (drawn ++ context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = Likelihood.weakenAll drawn (outer boundVar)) :
    Pure (peak.subst outer) := by
  have weakened := subst_pure fact.ceiling_pure call callPure
  rw [Density.Likelihood.CeilingFact.call_eq_beneath unfolds drawn call outer reads] at weakened
  exact (weakenAll_admitted drawn _).symm.trans weakened

/-- Moving beneath binders keeps a phrase safe everywhere. -/
@[trust_claim] theorem safe_weakenAll {judgment : Judgment} (drawn : List Ty)
    {phrase : Phrase context judgment} (safe : Meaning.Safe phrase Probability.Measure.Set.univ) :
    Meaning.Safe (Likelihood.weakenAll drawn phrase) Probability.Measure.Set.univ := by
  induction drawn with
  | nil => exact safe
  | cons bound rest step =>
      exact Meaning.Safe.rename (Likelihood.weakenAll rest phrase) (Renaming.weaken bound) step

/-- A phrase moved beneath binders means itself below them. -/
@[trust_claim] theorem meaning_weakenAll {judgment : Judgment} (drawn : List Ty)
    {phrase : Phrase context judgment} (safe : Meaning.Safe phrase Probability.Measure.Set.univ)
    (weakenedSafe : Meaning.Safe (Likelihood.weakenAll drawn phrase) Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment (drawn ++ context)).Carrier) :
    meaning (Likelihood.weakenAll drawn phrase) weakenedSafe input =
      meaning phrase safe (dropAll drawn input) := by
  induction drawn with
  | nil => rfl
  | cons bound rest step =>
      exact (Meaning.Safe.Meaning.weaken (Likelihood.weakenAll rest phrase)
          (safe_weakenAll rest safe) weakenedSafe input.1 input.2).trans
        (step (safe_weakenAll rest safe) input.2)

/-- At a call beneath the binders `drawn`, the call's value is at most the peak
called at the values below them. -/
@[trust_claim] theorem _root_.RePPL.Inference.Density.Likelihood.CeilingFact.call_bound_beneath
    {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0} (fact : Density.Likelihood.CeilingFact value ceiling)
    {peak : Δg ⊢ ℝ>0} {inner : Substitution Δg Δ} (unfolds : ceiling = peak.subst inner)
    (drawn : List Ty) (call : Substitution Δ (drawn ++ context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (images : ∀ {τ : Ty} (boundVar : Var Δ τ),
      Meaning.Safe (call boundVar) Probability.Measure.Set.univ)
    (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = Likelihood.weakenAll drawn (outer boundVar))
    (valueSafe : Meaning.Safe (value.subst call) Probability.Measure.Set.univ)
    (boundSafe : Meaning.Safe (peak.subst outer) Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment (drawn ++ context)).Carrier) :
    le (meaning (value.subst call) valueSafe input).val
      (meaning (peak.subst outer) boundSafe (dropAll drawn input)).val := by
  have called := fact.subst call callPure images
  have dominated := called.dominates input
  have moved := Density.Likelihood.CeilingFact.call_eq_beneath unfolds drawn call outer reads
  have read := congrArg (fun reading => reading input)
    (Meaning.Safe.Meaning.meaning_congr called.ceiling_safe (safe_weakenAll drawn boundSafe) moved)
  rw [read, meaning_weakenAll drawn boundSafe] at dominated
  exact dominated

/-! ### Mass ceilings -/

/-- Every reading of `program` safe everywhere has positive mass bounded by the
ceiling at every semantic input, including inputs holding thunks. -/
def MassCeiling {grade : Grade} {ty : Ty} (program : Code context grade ty)
    (ceiling : (Meaning.Space.Types.environment context).Carrier → NNReal) : Prop :=
  ∀ (safe : Meaning.Safe program Probability.Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier),
    ENNReal.lt ENNReal.zero
        ((Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
            (meaning program safe input)).val
          Set.univ) ∧
      ENNReal.le
        ((Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
            (meaning program safe input)).val
          Set.univ)
        (ENNReal.finite (ceiling input))

/-- A probability has mass one. -/
@[trust_claim] theorem MassCeiling.probability {ty : Ty} (program : context ⊢ Prob ty) :
    MassCeiling program (fun _ => NNReal.one) := fun safe input => by
  have total :
      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
              (meaning program safe input)).val
            Set.univ = ENNReal.one := Probability.QuasiBorel.SFinite.ofProbability_univ _
  rw [total]
  exact ⟨ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero, ENNReal.le_refl _⟩

/-- A positive score has its weight as its mass. -/
@[trust_claim] theorem MassCeiling.score (weight : context ⊢ ℝ≥0)
    (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ)
    (ceiling : (Meaning.Space.Types.environment context).Carrier → NNReal)
    (positive : ∀ input, NNReal.lt NNReal.zero (meaning weight weightSafe input))
    (bounded : ∀ input, NNReal.le (meaning weight weightSafe input) (ceiling input)) :
    MassCeiling (.score weight) ceiling := fun safe input => by
  have mass :
      (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space .unit)
              (meaning (.score weight) safe input)).val
            Set.univ = ENNReal.finite (meaning weight weightSafe input) := by
    rw [Meaning.Safe.Rules.score_apply _ safe weightSafe]
    change Probability.QuasiBorel.SFinite.mass _
      (Meaning.Space.Primitive.scoreValue (meaning weight weightSafe input)) = _
    rw [Meaning.Space.Primitive.scoreValue_apply, Probability.QuasiBorel.SFinite.mass_map,
      Probability.QuasiBorel.SFinite.mass_score]
  rw [mass]
  exact ⟨positive input, bounded input⟩

/-- Binding integrates the continuation's mass against the source's law. The
intermediate type may be higher order. The continuation's safety everywhere is
its own premise, since the bind's says nothing of it off the source's
support. -/
@[trust_claim] theorem MassCeiling.bind {first ty : Ty} {left right : Grade}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    {sourceCeiling : (Meaning.Space.Types.environment context).Carrier → NNReal}
    (continuationCeiling : (Meaning.Space.Types.environment context).Carrier → NNReal)
    (continuationSafe : Meaning.Safe continuation Probability.Measure.Set.univ)
    (sourceMass : MassCeiling source sourceCeiling)
    (continuationMass : MassCeiling continuation (fun pair => continuationCeiling pair.2)) :
    MassCeiling (.bind source continuation)
      (fun input => NNReal.mul (sourceCeiling input) (continuationCeiling input)) :=
  fun safe input => by
    have sourceSafe : Meaning.Safe source Probability.Measure.Set.univ :=
      Meaning.Safe.bind_source safe
    let sourceLaw := Meaning.Space.Monad.Laws.embed left (Meaning.Space.Types.space first)
      (meaning source sourceSafe input)
    let reading := Probability.QuasiBorel.Hom.comp
      (Meaning.Space.Monad.Laws.embed right (Meaning.Space.Types.space ty))
      (Probability.QuasiBorel.Hom.comp (meaning continuation continuationSafe)
        (Probability.QuasiBorel.Space.pair
          (Probability.QuasiBorel.Hom.identity (Meaning.Space.Types.space first))
          (Probability.QuasiBorel.Hom.constant (Meaning.Space.Types.space first)
            (Meaning.Space.Types.environment context) input)))
    have mass :
        (Meaning.Space.Monad.Laws.embed (Grade.join left right) (Meaning.Space.Types.space ty)
                (meaning (.bind source continuation) safe input)).val
              Set.univ = lintegral sourceLaw.val (fun value => (reading value).val Set.univ) := by
      change Probability.QuasiBorel.SFinite.mass _
        (Meaning.Space.Monad.Laws.embed (Grade.join left right) (Meaning.Space.Types.space ty)
          (meaning (.bind source continuation) safe input)) = _
      rw [Meaning.Safe.Meaning.bind_embed_everywhere source continuation safe sourceSafe
          continuationSafe,
        Probability.QuasiBorel.SFinite.mass_bind]
      rfl
    obtain ⟨sourcePositive, sourceBounded⟩ := sourceMass sourceSafe input
    rw [mass]
    refine ⟨lintegral_positive _ (region := Set.univ) sourcePositive
        ((Probability.QuasiBorel.SFinite.toKernel reading).measurable
          (Probability.Measure.Space.univ (Meaning.Space.Types.space ty).toMeasurable))
        (fun value _ => (continuationMass continuationSafe (value, input)).1),
      ?_⟩
    refine ENNReal.le_trans
      (lintegral_mono _ (upper := fun _ => ENNReal.finite (continuationCeiling input))
        (fun value => (continuationMass continuationSafe (value, input)).2))
      ?_
    rw [lintegral_const, ENNReal.mul_comm, ← ENNReal.finite_mul_finite]
    exact ENNReal.mul_le_mul_right sourceBounded _

/-- Every semantic mass ceiling specializes to the first-order kernel
observation, with the same source and bound. -/
@[trust_claim] theorem MassCeiling.atAtomic {grade : Grade} {ty : Ty}
    {program : Code context grade ty}
    {ceiling : (Meaning.Space.Types.environment context).Carrier → NNReal}
    (mass : MassCeiling program ceiling) {environment : FirstOrderContext context}
    {result : FirstOrder ty}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (input : Env base context) :
    ENNReal.lt ENNReal.zero (model.kernel input Set.univ) ∧
      ENNReal.le (model.kernel input Set.univ)
        (ENNReal.finite
          (ceiling (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input))) := by
  have total : model.kernel input Set.univ =
      (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (meaning program model.safe
            (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input))).val
        Set.univ := by
    rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      Meaning.FirstOrder.Values.lawMeasure_eq]
    exact Probability.Measure.Measure.map_apply _ (Meaning.Space.Comparison.toAtomic result)
      (Meaning.FirstOrder.Values.toAtomic_measurable result) result.space.univ
  rw [total]
  exact mass model.safe (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input)

/-- Every first-order mass observation covers all semantic inputs. -/
@[trust_claim] theorem MassCeiling.ofAtomic {grade : Grade} {ty : Ty}
    {program : Code context grade ty} (environment : FirstOrderContext context)
    (result : FirstOrder ty) {ceiling : (Meaning.Space.Types.environment context).Carrier → NNReal}
    (mass : ∀ (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
      (input : Env base context),
      ENNReal.lt ENNReal.zero (model.kernel input Set.univ) ∧
        ENNReal.le (model.kernel input Set.univ)
          (ENNReal.finite
            (ceiling (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input)))) :
    MassCeiling program ceiling := by
  intro safe input
  let model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program := ⟨safe⟩
  have total : model.kernel (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
        Set.univ =
      (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (meaning program safe input)).val
        Set.univ := by
    rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment,
      Meaning.FirstOrder.Values.lawMeasure_eq]
    exact Probability.Measure.Measure.map_apply _ (Meaning.Space.Comparison.toAtomic result)
      (Meaning.FirstOrder.Values.toAtomic_measurable result) result.space.univ
  have observed := mass model (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
  rw [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment, total] at observed
  exact observed

/-- Positive finite evidence at every input, from a mass ceiling. -/
@[trust_claim] theorem MassCeiling.normalizable {grade : Grade} {ty : Ty}
    {program : Code context grade ty}
    {ceiling : (Meaning.Space.Types.environment context).Carrier → NNReal}
    (mass : MassCeiling program ceiling) {environment : FirstOrderContext context}
    {result : FirstOrder ty}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (input : Env base context) : Measure.IsNormalizable (model.kernel input) := by
  obtain ⟨positive, bounded⟩ := mass.atAtomic model input
  exact { finite := ⟨ENNReal.finite_of_le bounded True.intro⟩
          nonzero := ENNReal.zero_lt_iff_ne_zero.mp positive }

/-- The same at a named program, through the equation of its definition. -/
@[trust_claim] theorem MassCeiling.normalizable_of_eq {grade : Grade} {ty : Ty}
    {program body : Code context grade ty}
    {ceiling : (Meaning.Space.Types.environment context).Carrier → NNReal} (same : program = body)
    (mass : MassCeiling body ceiling) {environment : FirstOrderContext context}
    {result : FirstOrder ty}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (input : Env base context) : Measure.IsNormalizable (model.kernel input) := by
  subst same
  exact mass.normalizable model input

/-! ### The laws as the reader applies them

Beneath the binders `drawn`, every ceiling is a function of the scope below
them, so each law below states its ceiling as `beneath drawn` of one. -/

/-- The ceiling a registered ceiling's peak gives, as a weight. -/
noncomputable def peakCeiling (bound : context ⊢ ℝ>0)
    (boundSafe : Meaning.Safe bound Probability.Measure.Set.univ) :
    (Meaning.Space.Types.environment context).Carrier → NNReal :=
  fun input => ⟨(meaning bound boundSafe input).val, (meaning bound boundSafe input).property.left⟩

/-- A probability beneath binders has ceiling one. -/
@[trust_claim] theorem MassCeiling.probability_beneath (drawn : List Ty) {ty : Ty}
    (program : (drawn ++ context) ⊢ Prob ty) :
    MassCeiling program
      (beneath drawn (fun _ : (Meaning.Space.Types.environment context).Carrier => NNReal.one)) :=
  MassCeiling.probability program

/-- A bind beneath binders multiplies its parts' ceilings. -/
@[trust_claim] theorem MassCeiling.bind_beneath (drawn : List Ty) {first ty : Ty}
    {left right : Grade} {source : Code (drawn ++ context) left first}
    {continuation : Code (first :: (drawn ++ context)) right ty}
    (sourceCeiling continuationCeiling : (Meaning.Space.Types.environment context).Carrier → NNReal)
    (continuationSafe : Meaning.Safe continuation Probability.Measure.Set.univ)
    (sourceMass : MassCeiling source (beneath drawn sourceCeiling))
    (continuationMass : MassCeiling continuation (beneath (first :: drawn) continuationCeiling)) :
    MassCeiling (.bind source continuation)
      (beneath drawn (fun input => NNReal.mul (sourceCeiling input) (continuationCeiling input))) :=
  MassCeiling.bind (beneath drawn continuationCeiling) continuationSafe sourceMass continuationMass

/-- A score of a positive call beneath binders has the call's registered
ceiling, read at the scope below them. The call's arguments, the called value
and the peak are pure, so each is safe everywhere. -/
@[trust_claim] theorem MassCeiling.call_beneath {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : Density.Likelihood.CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0}
    {inner : Substitution Δg Δ} (unfolds : ceiling = peak.subst inner) (drawn : List Ty)
    (call : Substitution Δ (drawn ++ context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = Likelihood.weakenAll drawn (outer boundVar))
    (valuePure : Pure (value.subst call)) (boundPure : Pure (peak.subst outer)) :
    MassCeiling (.score (.widen (e := .nonneg) rfl (value.subst call)))
      (beneath drawn
        (peakCeiling (peak.subst outer)
          (Meaning.Safe.of_pure boundPure Probability.Measure.Set.univ))) :=
  have images : ∀ {τ : Ty} (boundVar : Var Δ τ),
      Meaning.Safe (call boundVar) Probability.Measure.Set.univ := fun boundVar =>
        Meaning.Safe.of_pure (callPure boundVar) _
  have valueSafe := Meaning.Safe.of_pure valuePure Probability.Measure.Set.univ
  have weightSafe := Meaning.Safe.unary (.widen (d := .positive) (e := .nonneg) rfl) valueSafe
  MassCeiling.score (.widen (e := .nonneg) rfl (value.subst call)) weightSafe
    (beneath drawn
      (peakCeiling (peak.subst outer)
        (Meaning.Safe.of_pure boundPure Probability.Measure.Set.univ)))
    (fun input => by
      rw [Density.Likelihood.meaning_positiveToNNReal _ weightSafe valueSafe]
      exact (meaning (value.subst call) valueSafe input).property) (fun input => by
        rw [Density.Likelihood.meaning_positiveToNNReal _ weightSafe valueSafe]
        exact fact.call_bound_beneath unfolds drawn call callPure images outer reads valueSafe _
          input)

/-! ### On the global meaning

The forms below state mass ceilings over the global meaning of a program safe
everywhere. A bind's safety says nothing of its continuation off the source's
support, so the bind law takes the continuation's safety as its own argument. -/

open Meaning.Safe.Meaning (meaning)

namespace Reading

/-! ### Reading the chain -/

/-- One part of the chain, proved: `MassCeiling code (beneath drawn ceiling)`
with `ceiling` a function of the program's scope, and the scores it read. The
proof leaves open each bind's continuation safety, which the chain's shape does
not give. -/
structure ChainCeiling where
  proof : Expr
  ceiling : Expr
  scores : Nat
  obligations : Array MVarId := #[]

/-- What the walk found at one part of the chain. -/
inductive ChainOutcome where
  | proved (part : ChainCeiling)
  /-- A positive score whose ceiling the walk cannot read, for the reason the
  line gives. -/
  | refused (line : MessageData)
  /-- A constructor the walk does not read, or a weight that is not a
  positive value read as one. -/
  | absent

/-- The score `positiveToNNReal value` beneath the binders `drawn`, proved
from the registered ceiling at `value`'s head read below them, or the one line
that says why not. `scopes` are the scopes below each binder, newest first,
ending at the program's scope `outerScope`. -/
def callBeneath (value : Expr) (drawn scopes : List Expr) (outerScope : Expr) :
    TacticM (Except MessageData ChainCeiling) := do
  match ← Likelihood.Reading.callCeilingBeneath value m!"a score" m!"a draw" drawn scopes outerScope with
  | .error line => return .error line
  | .ok read =>
      let boundPure ← mkAppM ``Density.Likelihood.CeilingFact.call_pure_beneath
        #[read.fact, read.unfolds, read.drawn, read.call, read.callPure, read.outer, read.reads]
      let proof ← mkAppM ``MassCeiling.call_beneath
        #[read.fact, read.unfolds, read.drawn, read.call, read.callPure, read.outer, read.reads,
          read.valuePure, boundPure]
      let boundSafe ← mkAppOptM ``Meaning.Safe.of_pure
        #[none, none, none, none, some boundPure, some (← Density.Registry.wholeSpace read.bound)]
      let ceiling ← mkAppM ``peakCeiling #[read.bound, boundSafe]
      return .ok { proof, ceiling, scores := 1 }

/-- Read one part of the chain beneath the binders `drawn`. `scopes` are the
scopes below each binder, newest first, ending at the program's scope
`outerScope`. A probability is read whole; a bind and a score are read by
their parts; any other constructor stops the walk. -/
partial def walkChain (code : Expr) (drawn scopes : List Expr) (outerScope : Expr) :
    TacticM ChainOutcome := do
  let drawnTerm ← Likelihood.Reading.drawnList drawn
  let (``Phrase, #[_, judgment]) := (← whnfR (← inferType code)).getAppFnArgs
    | return .absent
  let (``Judgment.code, #[grade, _]) := (← whnfR judgment).getAppFnArgs | return .absent
  if (← whnfR grade).isConstOf ``Grade.prob then
    let proof ← mkAppOptM ``MassCeiling.probability_beneath
      #[some outerScope, some drawnTerm, none, some code]
    let ceiling ← withLocalDeclD `input (← mkAppM ``Probability.QuasiBorel.Space.Carrier
        #[← mkAppM ``Meaning.Space.Types.environment #[outerScope]]) fun input => do
      mkLambdaFVars #[input] (mkConst ``Probability.Real.NNReal.one)
    return .proved { proof, ceiling, scores := 0 }
  let reduced ← whnfR code
  match reduced.getAppFnArgs with
  | (``Phrase.bind, #[scope, first, _, _, _, source, continuation]) =>
      let sourceOutcome ← walkChain source drawn scopes outerScope
      let .proved sourcePart := sourceOutcome | return sourceOutcome
      let continuationOutcome ←
        walkChain continuation (first :: drawn) (scope :: scopes) outerScope
      let .proved continuationPart := continuationOutcome | return continuationOutcome
      let continuationSafe ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``Meaning.Safe #[continuation, ← Density.Registry.wholeSpace continuation])
      let proof ← mkAppOptM ``MassCeiling.bind_beneath
        #[some outerScope, some drawnTerm, none, none, none, none, none, none,
          some sourcePart.ceiling, some continuationPart.ceiling, some continuationSafe,
          some sourcePart.proof, some continuationPart.proof]
      let ceiling ← withLocalDeclD `input (← mkAppM ``Probability.QuasiBorel.Space.Carrier
          #[← mkAppM ``Meaning.Space.Types.environment #[outerScope]]) fun input => do
        mkLambdaFVars #[input] (← mkAppM ``Probability.Real.NNReal.mul
          #[(mkApp sourcePart.ceiling input).headBeta,
            (mkApp continuationPart.ceiling input).headBeta])
      let obligations := (sourcePart.obligations ++ continuationPart.obligations).push
        continuationSafe.mvarId!
      return .proved
        { proof, ceiling, scores := sourcePart.scores + continuationPart.scores, obligations }
  | (``Phrase.score, #[_, weight]) =>
      -- Only a positive value read as a weight is read; any other weight
      -- stops the walk, as an unread constructor does.
      let some operand ← Likelihood.Reading.widenOperand? ``Domain.positive ``Domain.nonneg weight
        | return .absent
      match ← callBeneath operand drawn scopes outerScope with
      | .ok part => return .proved part
      | .error line => return .refused line
  | _ => return .absent

/-- What the chain rule did with a normalizability goal. -/
inductive SequentialOutcome where
  /-- Closed, leaving the continuations' safety everywhere open. -/
  | closed (obligations : List MVarId)
  /-- The program is a chain the rule cannot close, for the reason the line
  gives. -/
  | refused (line : MessageData)
  /-- The program is not a chain the rule reads. -/
  | absent

/-- Close `IsNormalizable (⟦i⟧ input)` for a bind chain of probabilities and
positive scores, through `MassCeiling.normalizable_of_eq`. A chain with no score is not this rule's. A closed chain leaves its continuations' safety to
`derive`. -/
def closeSequential (goal : MVarId) (program : Expr) : TacticM SequentialOutcome :=
  goal.withContext do
    let program := (← instantiateMVars program).consumeMData
    let view ← Surface.Program.View.ProgramView.read 32 program
      (fun current => return current.isAppOf ``Phrase.bind) (sourceDefinitions := true)
    if view.exhausted then throwError "derive: source view exhausted 32 expansions at {view.source}"
    let (body, same) := (view.program, view.equation)
    unless (← whnfR body).isAppOf ``Phrase.bind do return .absent
    let (``Phrase, #[outerScope, _]) := (← whnfR (← inferType program)).getAppFnArgs
      | return .absent
    let rule := MessageData.ofConstName ``MassCeiling.normalizable_of_eq
    let part ← match ← walkChain body [] [] outerScope with
      | .absent => return .absent
      | .refused line => return .refused m!"`{rule}` {line}"
      | .proved part => pure part
    if part.scores == 0 then
      return .absent
    let saved ← saveState
    try
      let closing ← mkConstWithFreshMVarLevels ``MassCeiling.normalizable_of_eq
      let (arguments, _, _) ← forallMetaTelescopeReducing (← inferType closing)
      for (index, proof) in [(6, same), (7, part.proof)] do
        unless ← isDefEq arguments[index]! proof do
          saved.restore
          return .refused m!"`{rule}` does not take the chain's ceiling"
      let own ← getMVars (← instantiateMVars (← goal.getType))
      let goals ← goal.apply (mkAppN closing arguments)
      let own ← own.filterMapM fun pending => do
        let filled ← instantiateMVars (.mvar pending)
        pure (if filled.isMVar then some filled.mvarId! else none)
      let goals := goals.filter fun side => !own.contains side && !part.obligations.contains side
      if goals.isEmpty then
        return .closed part.obligations.toList
      saved.restore
      return .refused m!"`{rule}` leaves \
        {MessageData.joinSep (← goals.mapM fun side => do
          pure (MessageData.ofExpr (← instantiateMVars (← side.getType)))) ", "}"
    catch _ =>
      saved.restore
      return .refused m!"`{rule}` does not apply to the chain"

end Reading

end RePPL.Inference.Derive.Bracket.Sequential

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
