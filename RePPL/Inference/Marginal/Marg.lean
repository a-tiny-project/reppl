module

public import RePPL.Ch.Meaning.Square
public import RePPL.Ch.Meaning.Law

@[expose] public section

set_option autoImplicit false

/-! # The marginalization judgment on code

`Marg P entry M keep R exit Q` relates a source computation `M : Code Γ g A`
to a residual `R : Code Δ h B`. The entry reads the source environment's law
off a residual environment: it is the belief before. The source keeps
`keep (a, γ)` of its result and environment. The residual keeps its whole
environment beside its result, and the exit reads what the source kept off
that: it is the belief after. At every residual environment `δ` satisfying
`P`, the two corners commute (`Square.Commutes`), and the residual's result
law there is concentrated on the results `b` with `Q (b, δ)`.

Nothing here names a distribution family or a model. The rules, one per
construct of the language:

* **Pass.** `Marg.identity`: a program against itself, under no belief.
* **Defer.** `Marg.of_ret`: the residual returns a value; the belief after, at
  that value, is the belief before followed by the source.
* **Sequence.** `Marg.seq_under`: the continuation is judged at the belief the
  first part leaves, and the equations tying the sequence to its parts are
  asked under the binds at valid environments, not at every point.
  `Marg.block` is the form a block takes: the first part keeps everything, and
  the continuation keeps and is read back with the bound variable dropped.
* **Consequence.** `Marg.strengthen` strengthens `P` and weakens `Q`, the
  weakening under `P` at the same environment; `Marg.exit_congr` replaces the
  exit where `Q` holds; `Marg.source_congr` and `Marg.residual_congr` replace
  a program by one of the same law, at any grade; `Marg.map` keeps less.
* **Force.** `Marg.force`: the residual runs a prefix the source does not,
  when the belief before is that prefix's law followed by the belief the rest
  is judged at. `Marg.returning` is the suffix: the residual returns a
  value of its result in place of its result, read back at that value.

Readings of a finished derivation: `Marg.top` for the law and `Marg.mass`
with `Marg.carries` for the weight. The top reading says the two programs
agree only when `keep` is the result projection and the exit an unweighted
point mass: with `keep` constant it holds of any two programs of equal mass.

`keeps` is stated at the residual's result law with its environment fixed, so
a postcondition that carries the precondition is `Q (b, δ) := valid b ∧ P δ`.
`Marg.keepsAll` gives the field at the kept law.
-/

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square

export _root_.RePPL.Ch.Meaning.Law (law law_mass law_bind law_ret law_rename law_score)

variable {Γ Δ : Ctx} {A B C D : Ty} {g h : Grade}

/-- A computation's law, keeping `keep` of its result beside its environment. -/
noncomputable def kept {K : Space.{0, 0} SFinite.realSource} (M : Code Γ g A)
    (safe : Safe M Measure.Set.univ) (keep : Hom (environment (A :: Γ)) K) :
    Hom (environment Γ) (SFinite.object K) :=
  SFinite.bindContext (law M safe)
    (Hom.comp (SFinite.unit K) (Hom.comp keep (Space.swap (environment Γ) (space A))))

/-- The residual keeps its whole environment beside its result. -/
noncomputable abbrev keepAll (R : Code Δ h B) (safe : Safe R Measure.Set.univ) :
    Hom (environment Δ) (SFinite.object (environment (B :: Δ))) :=
  kept R safe (Hom.identity _)

/-- **Factoring.** `M'` runs as `M` at its environment read through `pull`:
at every point, `M'`'s law is `M`'s at the pulled point. Placement's
programs are related to the step's by it (`Marg.placeOn`); renaming and
substitution produce it. It holds for every proof of safety, so it is stated
once for all of them. -/
def Factors {Γ' : Ctx} {g' : Grade} (M' : Code Γ' g' A) (M : Code Γ g A)
    (pull : Hom (environment Γ') (environment Γ)) : Prop :=
  ∀ (safe' : Safe M' Measure.Set.univ) (safe : Safe M Measure.Set.univ) point,
    law M' safe' point = law M safe (pull point)

/-- The bound variable dropped from beneath a result. -/
noncomputable def dropMiddle : Hom (environment (C :: A :: Γ)) (environment (C :: Γ)) :=
  Space.pair (Space.first _ _) (Hom.comp (Space.second _ _) (Space.second _ _))

/-- **The judgment.** At every residual environment `δ` satisfying `P`, the
source run on the entry frame's law, keeping `keep`, is the residual run there
keeping its environment, read back through the exit frame; and the residual's
result law at `δ` is concentrated on the results `b` with `Q (b, δ)`. -/
structure Marg {K : Space.{0, 0} SFinite.realSource} (P : (environment Δ).Carrier → Prop)
    (entry : Hom (environment Δ) (SFinite.object (environment Γ)))
    (M : Code Γ g A) (keep : Hom (environment (A :: Γ)) K)
    (R : Code Δ h B) (exit : Hom (environment (B :: Δ)) (SFinite.object K))
    (Q : (environment (B :: Δ)).Carrier → Prop) : Prop where
  sourceSafe : Safe M Measure.Set.univ
  residualSafe : Safe R Measure.Set.univ
  commutes : ∀ residual, P residual →
    Commutes entry (kept M sourceSafe keep) (keepAll R residualSafe) exit residual
  keeps : ∀ residual, P residual →
    SFinite.Concentrated (law R residualSafe residual) fun result => Q (result, residual)

section Kept

variable {K K' : Space.{0, 0} SFinite.realSource}

theorem kept_apply (M : Code Γ g A) (safe : Safe M Measure.Set.univ)
    (keep : Hom (environment (A :: Γ)) K) (input : (environment Γ).Carrier) :
    kept M safe keep input =
      SFinite.bind (law M safe input)
        (Hom.comp (SFinite.unit K)
          (Hom.comp keep (Space.pair (Hom.identity (space A))
            (Hom.constant (space A) (environment Γ) input)))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

/-- Keeping less is mapping what was kept. -/
theorem kept_comp (M : Code Γ g A) (safe : Safe M Measure.Set.univ)
    (keep : Hom (environment (A :: Γ)) K) (after : Hom K K') (input : (environment Γ).Carrier) :
    kept M safe (Hom.comp after keep) input =
      SFinite.bind (kept M safe keep input) (Hom.comp (SFinite.unit K') after) := by
  rw [kept_apply, kept_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun result =>
    (SFinite.pure_bind (keep (result, input)) (Hom.comp (SFinite.unit K') after)).symm

/-- A sequence keeping `keep` is the first part keeping its environment, then
the continuation keeping `keep` with the bound variable dropped. -/
theorem kept_bind {g' : Grade} (M : Code Γ g A) (N : Code (A :: Γ) g' C)
    (safe : Safe (Phrase.bind M N) Measure.Set.univ) (firstSafe : Safe M Measure.Set.univ)
    (secondSafe : Safe N Measure.Set.univ) (keep : Hom (environment (C :: Γ)) K)
    (input : (environment Γ).Carrier) :
    kept (Phrase.bind M N) safe keep input =
      SFinite.bind (keepAll M firstSafe input)
        (kept N secondSafe (Hom.comp keep dropMiddle)) := by
  rw [kept_apply, kept_apply, law_bind M N safe firstSafe secondSafe, SFinite.bind_assoc,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun result => ?_
  show _ = SFinite.bind (SFinite.pure (environment (A :: Γ)) (result, input))
    (kept N secondSafe (Hom.comp keep dropMiddle))
  rw [SFinite.pure_bind, kept_apply]
  exact SFinite.bind_congr rfl fun _ => rfl

/-- The residual of a sequence keeping its environment: both parts keeping
theirs, with the bound variable dropped. -/
theorem keepAll_bind {h' : Grade} (R : Code Δ h B) (S : Code (B :: Δ) h' D)
    (safe : Safe (Phrase.bind R S) Measure.Set.univ) (firstSafe : Safe R Measure.Set.univ)
    (secondSafe : Safe S Measure.Set.univ) (input : (environment Δ).Carrier) :
    keepAll (Phrase.bind R S) safe input =
      SFinite.bind (SFinite.bind (keepAll R firstSafe input) (keepAll S secondSafe))
        (Hom.comp (SFinite.unit _) dropMiddle) := by
  refine (kept_bind R S safe firstSafe secondSafe (Hom.identity _) input).trans ?_
  rw [SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun inner =>
    kept_comp S secondSafe (Hom.identity _) dropMiddle inner

end Kept

/-- A law is concentrated on a predicate that holds everywhere. -/
theorem concentrated_of_forall {X : Space.{0, 0} SFinite.realSource} {law : SFinite.Law X}
    {holds : X.Carrier → Prop} (all : ∀ point, holds point) : SFinite.Concentrated law holds :=
  SFinite.concentrated_of_forall law all

theorem concentrated_bind {X Y : Space.{0, 0} SFinite.realSource} {law : SFinite.Law X}
    {kernel : Hom X (SFinite.object Y)} {first : X.Carrier → Prop} {second : Y.Carrier → Prop}
    (holds : SFinite.Concentrated law first)
    (each : ∀ point, first point → SFinite.Concentrated (kernel point) second) :
    SFinite.Concentrated (SFinite.bind law kernel) second :=
  SFinite.concentrated_bind_on law kernel (SFinite.concentrated_mono holds each)

theorem concentrated_map {X Y : Space.{0, 0} SFinite.realSource} {law : SFinite.Law X}
    {function : Hom X Y} {first : X.Carrier → Prop} {second : Y.Carrier → Prop}
    (holds : SFinite.Concentrated law first)
    (maps : ∀ point, first point → second (function point)) :
    SFinite.Concentrated (SFinite.bind law (Hom.comp (SFinite.unit Y) function)) second :=
  concentrated_bind holds fun point here => SFinite.concentrated_pure (function point) (maps point here)

section Rules

variable {K K' : Space.{0, 0} SFinite.realSource}
  {P : (environment Δ).Carrier → Prop}
  {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
  {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K}
  {R : Code Δ h B} {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
  {Q : (environment (B :: Δ)).Carrier → Prop}

/-- The field at the kept law: the residual keeps its environment beside a
result on which `Q` holds. -/
theorem Marg.keepsAll (judgment : Marg P entry M keep R exit Q)
    (residual : (environment Δ).Carrier) (holds : P residual) :
    SFinite.Concentrated (keepAll R judgment.residualSafe residual) Q := by
  rw [kept_apply R judgment.residualSafe (Hom.identity _) residual]
  exact concentrated_map (judgment.keeps residual holds) fun _ here => here

/-- **Pass-through.** A program related to itself, entered and read back by
the unit: what is left unchanged needs no belief. -/
theorem Marg.identity (M : Code Γ g A) (safe : Safe M Measure.Set.univ) :
    Marg (fun _ => True) (SFinite.unit (environment Γ)) M (Hom.identity _) M
      (SFinite.unit (environment (A :: Γ))) (fun _ => True) :=
  ⟨safe, safe, fun residual _ =>
    (SFinite.pure_bind residual (kept M safe (Hom.identity _))).trans (SFinite.bind_unit _).symm,
    fun _ _ => concentrated_of_forall fun _ => trivial⟩

/-- **Consequence.** Strengthen the precondition, weaken the postcondition. The
weakening may assume the strengthened precondition at the same environment. -/
theorem Marg.strengthen (judgment : Marg P entry M keep R exit Q)
    {P' : (environment Δ).Carrier → Prop} {Q' : (environment (B :: Δ)).Carrier → Prop}
    (pre : ∀ residual, P' residual → P residual)
    (post : ∀ point : (environment (B :: Δ)).Carrier, P' point.2 → Q point → Q' point) :
    Marg P' entry M keep R exit Q' :=
  ⟨judgment.sourceSafe, judgment.residualSafe,
    fun residual holds => judgment.commutes residual (pre residual holds),
    fun residual holds => concentrated_mono (judgment.keeps residual (pre residual holds))
      fun result here => post (result, residual) holds here⟩

/-- **Consequence.** The exit matters only where the residual keeps. -/
theorem Marg.exit_congr (judgment : Marg P entry M keep R exit Q)
    {exit' : Hom (environment (B :: Δ)) (SFinite.object K)}
    (agree : ∀ point, Q point → exit' point = exit point) :
    Marg P entry M keep R exit' Q :=
  ⟨judgment.sourceSafe, judgment.residualSafe,
    fun residual holds => (judgment.commutes residual holds).trans
      (judgment.keepsAll residual holds exit exit' fun point here => (agree point here).symm),
    judgment.keeps⟩

/-- **Sequencing, under the binds.** The first part keeps `keep₁` into the
continuation's context `Γ₁`; the continuation `N₀` runs there. Two
restrictions tie the sequence to its parts, each an equation under the binds at
valid environments: the source of `bind M N` keeping `keep` is the first
source then `N₀`'s (`sourceAt`), and the exit with the bound variable dropped
reads the parts' residual as the continuation's exit does (`exitAt`). -/
theorem Marg.seq_under {Γ₁ : Ctx} {g' g₀ h' : Grade} {N : Code (A :: Γ) g' C}
    {N₀ : Code Γ₁ g₀ C} {keep₁ : Hom (environment (A :: Γ)) (environment Γ₁)}
    {keep₂ : Hom (environment (C :: Γ₁)) K} {keep' : Hom (environment (C :: Γ)) K}
    {exit₁ : Hom (environment (B :: Δ)) (SFinite.object (environment Γ₁))}
    {S : Code (B :: Δ) h' D} {exit₂ : Hom (environment (D :: B :: Δ)) (SFinite.object K)}
    {exit' : Hom (environment (D :: Δ)) (SFinite.object K)}
    {Q₁ : (environment (B :: Δ)).Carrier → Prop} {Q₂ : (environment (D :: B :: Δ)).Carrier → Prop}
    {Q' : (environment (D :: Δ)).Carrier → Prop}
    (first : Marg P entry M keep₁ R exit₁ Q₁) (second : Marg Q₁ exit₁ N₀ keep₂ S exit₂ Q₂)
    (continuationSafe : Safe N Measure.Set.univ)
    (sourceAt : ∀ residual, P residual →
      SFinite.bind (entry residual)
          (kept (Phrase.bind M N) (Safe.bind first.sourceSafe continuationSafe) keep') =
        SFinite.bind (entry residual)
          (Hom.comp (SFinite.extend (kept N₀ second.sourceSafe keep₂))
            (kept M first.sourceSafe keep₁)))
    (exitAt : ∀ residual, P residual →
      SFinite.bind (SFinite.bind (keepAll R first.residualSafe residual)
          (keepAll S second.residualSafe)) (Hom.comp exit' dropMiddle) =
        SFinite.bind (SFinite.bind (keepAll R first.residualSafe residual)
          (keepAll S second.residualSafe)) exit₂)
    (keepsAt : ∀ point, Q₂ point → Q' (dropMiddle point)) :
    Marg P entry (Phrase.bind M N) keep' (Phrase.bind R S) exit' Q' := by
  refine ⟨Safe.bind first.sourceSafe continuationSafe,
    Safe.bind first.residualSafe second.residualSafe, fun residual holds => ?_,
    fun residual holds => ?_⟩
  · have composite := Commutes.seq Q₁ (first.commutes residual holds)
      (first.keepsAll residual holds) fun middle valid => second.commutes middle valid
    unfold Commutes at composite ⊢
    calc SFinite.bind (entry residual)
          (kept (Phrase.bind M N) (Safe.bind first.sourceSafe continuationSafe) keep')
        = SFinite.bind (entry residual)
            (Hom.comp (SFinite.extend (kept N₀ second.sourceSafe keep₂))
              (kept M first.sourceSafe keep₁)) := sourceAt residual holds
      _ = SFinite.bind (SFinite.bind (keepAll R first.residualSafe residual)
            (keepAll S second.residualSafe)) exit₂ := composite
      _ = SFinite.bind (SFinite.bind (keepAll R first.residualSafe residual)
            (keepAll S second.residualSafe)) (Hom.comp exit' dropMiddle) :=
          (exitAt residual holds).symm
      _ = SFinite.bind (SFinite.bind (SFinite.bind (keepAll R first.residualSafe residual)
            (keepAll S second.residualSafe)) (Hom.comp (SFinite.unit _) dropMiddle)) exit' :=
          (SFinite.bind_congr rfl fun point => (SFinite.pure_bind (dropMiddle point) exit').symm).trans
            (SFinite.bind_assoc _ _ _).symm
      _ = SFinite.bind (keepAll (Phrase.bind R S)
            (Safe.bind first.residualSafe second.residualSafe) residual) exit' :=
          congrArg (fun law => SFinite.bind law exit')
            (keepAll_bind R S _ first.residualSafe second.residualSafe residual).symm
  · rw [law_bind R S _ first.residualSafe second.residualSafe residual]
    exact concentrated_bind (first.keeps residual holds) fun middle valid =>
      concentrated_mono (second.keeps (middle, residual) valid) fun _ here => keepsAt _ here

end Rules

section Reading

variable {K K' : Space.{0, 0} SFinite.realSource}

/-- **The top reading.** At the top, with the residual's context the
source's, the unit entry and no precondition, what the source keeps is the
residual's kept law read back through the exit. -/
theorem Marg.top {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K} {R : Code Γ h B}
    {exit : Hom (environment (B :: Γ)) (SFinite.object K)}
    {Q : (environment (B :: Γ)).Carrier → Prop}
    (judgment : Marg (fun _ => True) (SFinite.unit (environment Γ)) M keep R exit Q)
    (input : (environment Γ).Carrier) :
    kept M judgment.sourceSafe keep input =
      SFinite.bind (keepAll R judgment.residualSafe input) exit :=
  (SFinite.pure_bind input _).symm.trans (judgment.commutes input trivial)

/-- A kernel whose law is a probability at every point satisfying `holds`. -/
def Belief {X Y : Space.{0, 0} SFinite.realSource} (kernel : Hom X (SFinite.object Y))
    (holds : X.Carrier → Prop) : Prop :=
  ∀ point, holds point → SFinite.mass Y (kernel point) = Real.ENNReal.one

theorem mass_bind_unit {Y Z : Space.{0, 0} SFinite.realSource} (law : SFinite.Law Y)
    (function : Hom Y Z) :
    SFinite.mass Z (SFinite.bind law (Hom.comp (SFinite.unit Z) function)) = SFinite.mass Y law := by
  rw [SFinite.mass_apply, SFinite.mass_apply]
  show (SFinite.map function law).val Measure.Set.univ = _
  rw [SFinite.map_val, Measure.Measure.map_apply _ _ _ (by exact Z.toMeasurable.univ)]
  rfl

theorem point_of_total {Y : Space.{0, 0} SFinite.realSource} (law : SFinite.Law Y)
    (total : SFinite.mass Y law = Real.ENNReal.one) :
    SFinite.bind law (Hom.comp (SFinite.unit _) (Hom.constant Y (Space.terminal SFinite.realSource) ())) =
      SFinite.pure (Space.terminal SFinite.realSource) () := by
  refine (SFinite.score_mass (SFinite.bind law (Hom.comp (SFinite.unit _)
    (Hom.constant Y (Space.terminal SFinite.realSource) ())))).symm.trans ?_
  rw [mass_bind_unit, total, SFinite.score_one]

/-- A law concentrated where a kernel is a probability keeps its mass through
the kernel. -/
theorem mass_bind_of_belief {X Y : Space.{0, 0} SFinite.realSource} {law : SFinite.Law X}
    {kernel : Hom X (SFinite.object Y)} {holds : X.Carrier → Prop}
    (concentrated : SFinite.Concentrated law holds) (belief : Belief kernel holds) :
    SFinite.mass Y (SFinite.bind law kernel) = SFinite.mass X law := by
  rw [← mass_bind_unit (SFinite.bind law kernel) (Hom.constant Y (Space.terminal SFinite.realSource) ()),
    ← mass_bind_unit law (Hom.constant X (Space.terminal SFinite.realSource) ()), SFinite.bind_assoc]
  exact congrArg (SFinite.mass _)
    (concentrated _ _ fun point here => point_of_total (kernel point) (belief point here))

/-- **The residual carries the weight.** When reading back through the exit
keeps the residual's mass, the source's side at a valid residual environment
has the residual's mass, so no score's factor can sit in the exit. The usual
producer of `carries` is `mass_bind_of_belief`, at `Q` or at any set the
residual's kept law is concentrated on. -/
theorem Marg.mass {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K}
    {R : Code Δ h B} {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (judgment : Marg P entry M keep R exit Q)
    (residual : (environment Δ).Carrier) (holds : P residual)
    (carries : SFinite.mass K (SFinite.bind (keepAll R judgment.residualSafe residual) exit) =
      SFinite.mass _ (keepAll R judgment.residualSafe residual)) :
    SFinite.mass K (SFinite.bind (entry residual) (kept M judgment.sourceSafe keep)) =
      SFinite.mass _ (keepAll R judgment.residualSafe residual) :=
  (congrArg (SFinite.mass K) (judgment.commutes residual holds)).trans carries

/-- **A belief carries.** An exit of mass one on the residual's
postcondition keeps the residual's mass: `Marg.mass`'s premise from the
judgment's own `keeps`. -/
theorem Marg.carries {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K}
    {R : Code Δ h B} {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (judgment : Marg P entry M keep R exit Q)
    (residual : (environment Δ).Carrier) (holds : P residual) (belief : Belief exit Q) :
    SFinite.mass K (SFinite.bind (keepAll R judgment.residualSafe residual) exit) =
      SFinite.mass _ (keepAll R judgment.residualSafe residual) :=
  mass_bind_of_belief (judgment.keepsAll residual holds) belief

end Reading

section Return

variable {K : Space.{0, 0} SFinite.realSource}

theorem kept_ret (value : Val Γ A) (safe : Safe (Phrase.ret value) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (keep : Hom (environment (A :: Γ)) K)
    (input : (environment Γ).Carrier) :
    kept (Phrase.ret value) safe keep input =
      SFinite.pure K (keep (Safe.Meaning.meaning value valueSafe input, input)) := by
  rw [kept_apply, law_ret value safe valueSafe, SFinite.pure_bind]
  rfl

/-- **A returning residual.** The residual returns a value: the exit at its
returned point is the source's kept law on the entry. -/
theorem Marg.of_ret {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K} (sourceSafe : Safe M Measure.Set.univ)
    (value' : Val Δ B) (value'Safe : Safe value' Measure.Set.univ)
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (exitAt : ∀ residual, P residual →
      exit (Safe.Meaning.meaning value' value'Safe residual, residual) =
        SFinite.bind (entry residual) (kept M sourceSafe keep))
    (keepsAt : ∀ residual, P residual →
      Q (Safe.Meaning.meaning value' value'Safe residual, residual)) :
    Marg P entry M keep (Phrase.ret value') exit Q := by
  refine ⟨sourceSafe, Safe.ret value'Safe, fun residual holds => ?_, fun residual holds => ?_⟩
  · unfold Commutes
    rw [kept_ret value' _ value'Safe (Hom.identity _) residual, SFinite.pure_bind]
    exact (exitAt residual holds).symm
  · rw [law_ret value' _ value'Safe residual]
    exact SFinite.concentrated_pure _ (keepsAt residual holds)

end Return

/-- **Sharing.** A reading of what a kernel draws and a reading of the point
it draws at are coupled at points satisfying `P` when the kernel is
concentrated where the two agree. At environments, with the entry frame as the
kernel, a loop's rows, a branch's condition and a returned value are shared
this way. -/
def Shares {X Y V : Space.{0, 0} SFinite.realSource} (P : X.Carrier → Prop)
    (entry : Hom X (SFinite.object Y)) (source : Hom Y V) (residual : Hom X V) : Prop :=
  ∀ point, P point → SFinite.Concentrated (entry point) fun input => source input = residual point

section Factoring

open Ch.Syntax.Binding

/-- **Substitution factors.** A program substituted along `substitution` has
the law of the program at the environment `pull` reads, when each image means
at every environment what `pull` puts at its variable. -/
theorem factors_subst (M : Code Γ g A) (substitution : Substitution Γ Δ)
    (images : ∀ {ty : Ty} (boundVar : Var Γ ty), Safe (substitution boundVar) Measure.Set.univ)
    (pull : Hom (environment Δ) (environment Γ))
    (reads : ∀ input {ty : Ty} (boundVar : Var Γ ty),
      Safe.Meaning.meaning (substitution boundVar) (images boundVar) input =
        Space.Types.lookup boundVar (pull input)) :
    Factors (M.subst substitution) M pull :=
  fun safe' safe point => congrArg (Space.Monad.Laws.embed g (space A))
    (Safe.Meaning.subst_at M safe substitution images safe' point (pull point) (reads point))

/-- **Lift factors.** A probability program lifted to the s-finite grade has
its law. -/
theorem factors_lift (M : Code Γ .prob A) : Factors (Phrase.lift M) M (Hom.identity _) :=
  fun safe' safe point => by
    show Safe.Meaning.meaning (Phrase.lift M) safe' point =
      Space.Monad.Laws.embed .prob (space A) (Safe.Meaning.meaning M safe point)
    rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
    exact Safe.lift_apply M safe' _

end Factoring

section Block

variable {C D : Ty} {K : Space.{0, 0} SFinite.realSource} {P : (environment Δ).Carrier → Prop}
  {entry : Hom (environment Δ) (SFinite.object (environment Γ))} {M : Code Γ g A} {R : Code Δ h B}

/-- **Sequence in a block.** The first part keeps its whole environment; the
continuation is judged at the belief it leaves, keeping and read back with the
bound variable dropped. -/
theorem Marg.block {g' h' : Grade} {N : Code (A :: Γ) g' C} {keep : Hom (environment (C :: Γ)) K}
    {exit₁ : Hom (environment (B :: Δ)) (SFinite.object (environment (A :: Γ)))}
    {S : Code (B :: Δ) h' D} {exit : Hom (environment (D :: Δ)) (SFinite.object K)}
    {Q₁ : (environment (B :: Δ)).Carrier → Prop} {Q₂ : (environment (D :: B :: Δ)).Carrier → Prop}
    {Q : (environment (D :: Δ)).Carrier → Prop}
    (first : Marg P entry M (Hom.identity _) R exit₁ Q₁)
    (second : Marg Q₁ exit₁ N (Hom.comp keep dropMiddle) S (Hom.comp exit dropMiddle) Q₂)
    (keepsAt : ∀ point, Q₂ point → Q (dropMiddle point)) :
    Marg P entry (Phrase.bind M N) keep (Phrase.bind R S) exit Q :=
  Marg.seq_under first second second.sourceSafe
    (fun _ _ => SFinite.bind_congr rfl fun input =>
      kept_bind M N _ first.sourceSafe second.sourceSafe keep input)
    (fun _ _ => rfl) keepsAt

end Block

section Congruence

variable {K : Space.{0, 0} SFinite.realSource} {P : (environment Δ).Carrier → Prop}
  {entry : Hom (environment Δ) (SFinite.object (environment Γ))} {M : Code Γ g A}
  {keep : Hom (environment (A :: Γ)) K} {R : Code Δ h B}
  {exit : Hom (environment (B :: Δ)) (SFinite.object K)} {Q : (environment (B :: Δ)).Carrier → Prop}

/-- **The source by its law.** A source of the same law at every point, at any
grade, is judged the same. -/
theorem Marg.source_congr {g' : Grade} {M' : Code Γ g' A} (judgment : Marg P entry M keep R exit Q)
    (safe : Safe M' Measure.Set.univ) (same : Factors M' M (Hom.identity _)) :
    Marg P entry M' keep R exit Q := by
  refine ⟨safe, judgment.residualSafe, fun residual holds => ?_, judgment.keeps⟩
  have square := judgment.commutes residual holds
  unfold Commutes at square ⊢
  rw [← square]
  refine SFinite.bind_congr rfl fun input => ?_
  rw [kept_apply, kept_apply, same safe judgment.sourceSafe input]
  rfl

/-- **The residual by its law.** A residual of the same law at every point, at
any grade, is judged the same. -/
theorem Marg.residual_congr {h' : Grade} {R' : Code Δ h' B} (judgment : Marg P entry M keep R exit Q)
    (safe : Safe R' Measure.Set.univ) (same : Factors R' R (Hom.identity _)) :
    Marg P entry M keep R' exit Q := by
  have kept' : ∀ residual, keepAll R' safe residual = keepAll R judgment.residualSafe residual :=
    fun residual => by
      unfold keepAll
      rw [kept_apply, kept_apply, same safe judgment.residualSafe residual]
      rfl
  refine ⟨judgment.sourceSafe, safe, fun residual holds => ?_, fun residual holds => ?_⟩
  · have square := judgment.commutes residual holds
    unfold Commutes at square ⊢
    rw [kept' residual]
    exact square
  · rw [same safe judgment.residualSafe residual]
    exact judgment.keeps residual holds

end Congruence

section Force

variable {K : Space.{0, 0} SFinite.realSource} {V : Ty} {h₀ : Grade}

/-- **Force.** The residual runs a prefix the source does not: the belief
before is the prefix's law followed by the belief the rest is judged at, and
the rest is read back with the prefix's result dropped. -/
theorem Marg.force {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {entry' : Hom (environment (V :: Δ)) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K}
    {R₀ : Code Δ h₀ V} {R : Code (V :: Δ) h B}
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {P' : (environment (V :: Δ)).Carrier → Prop}
    {Q' : (environment (B :: V :: Δ)).Carrier → Prop} {Q : (environment (B :: Δ)).Carrier → Prop}
    (prefixSafe : Safe R₀ Measure.Set.univ)
    (rest : Marg P' entry' M keep R (Hom.comp exit dropMiddle) Q')
    (forces : ∀ residual, P residual →
      entry residual = SFinite.bind (keepAll R₀ prefixSafe residual) entry')
    (holds : ∀ residual, P residual →
      SFinite.Concentrated (law R₀ prefixSafe residual) fun value => P' (value, residual))
    (keepsAt : ∀ point, Q' point → Q (dropMiddle point)) :
    Marg P entry M keep (Phrase.bind R₀ R) exit Q := by
  have residualSafe : Safe (Phrase.bind R₀ R) Measure.Set.univ :=
    Safe.bind prefixSafe rest.residualSafe
  refine ⟨rest.sourceSafe, residualSafe, fun residual here => ?_, fun residual here => ?_⟩
  · have forced : SFinite.Concentrated (keepAll R₀ prefixSafe residual) P' := by
      rw [kept_apply R₀ prefixSafe (Hom.identity _) residual]
      exact concentrated_map (holds residual here) fun _ valid => valid
    unfold Commutes
    rw [forces residual here, SFinite.bind_assoc,
      keepAll_bind R₀ R residualSafe prefixSafe rest.residualSafe residual, SFinite.bind_assoc,
      SFinite.bind_assoc]
    refine forced _ _ fun point valid => ?_
    have square := rest.commutes point valid
    unfold Commutes at square
    show SFinite.bind (entry' point) _ = SFinite.bind (keepAll R rest.residualSafe point) _
    rw [square]
    refine SFinite.bind_congr rfl fun inner => ?_
    show _ = SFinite.bind (SFinite.pure _ (dropMiddle inner)) exit
    rw [SFinite.pure_bind]
    rfl
  · rw [law_bind R₀ R residualSafe prefixSafe rest.residualSafe residual]
    exact concentrated_bind (holds residual here) fun value valid =>
      concentrated_mono (rest.keeps (value, residual) valid) fun result kept =>
        keepsAt (result, value, residual) kept

end Force

section Projection

variable {K K' : Space.{0, 0} SFinite.realSource}

/-- **Projection.** Keep less: post-compose what is kept, and the exit, by a
map. -/
theorem Marg.map {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K} {R : Code Δ h B}
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (judgment : Marg P entry M keep R exit Q) (after : Hom K K') :
    Marg P entry M (Hom.comp after keep) R (Hom.comp (SFinite.map after) exit) Q := by
  refine ⟨judgment.sourceSafe, judgment.residualSafe, fun residual holds => ?_, judgment.keeps⟩
  refine Eq.trans ?_ (Commutes.map (Hom.comp (SFinite.unit K') after)
    (judgment.commutes residual holds))
  exact SFinite.bind_congr rfl (kept_comp M judgment.sourceSafe keep after)

end Projection

section Returning

variable {K : Space.{0, 0} SFinite.realSource}

/-- **A returned value after the residual.** The residual returns a value of
its result and environment in place of its result: the belief after, at that
value, is the belief the residual left. -/
theorem Marg.returning {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K} {R : Code Δ h B}
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (judgment : Marg P entry M keep R exit Q) (value : Val (B :: Δ) D)
    (valueSafe : Safe value Measure.Set.univ)
    {exit' : Hom (environment (D :: Δ)) (SFinite.object K)}
    {Q' : (environment (D :: Δ)).Carrier → Prop}
    (exitAt : ∀ point, Q point →
      exit' (Safe.Meaning.meaning value valueSafe point, point.2) = exit point)
    (keepsAt : ∀ point, Q point → Q' (Safe.Meaning.meaning value valueSafe point, point.2)) :
    Marg P entry M keep (Phrase.bind R (Phrase.ret value)) exit' Q' := by
  have residualSafe : Safe (Phrase.bind R (Phrase.ret value)) Measure.Set.univ :=
    Safe.bind judgment.residualSafe (Safe.ret valueSafe)
  refine ⟨judgment.sourceSafe, residualSafe, fun residual holds => ?_, fun residual holds => ?_⟩
  · have square := judgment.commutes residual holds
    unfold Commutes at square ⊢
    rw [square, keepAll_bind R _ residualSafe judgment.residualSafe (Safe.ret valueSafe) residual,
      SFinite.bind_assoc, SFinite.bind_assoc]
    refine judgment.keepsAll residual holds _ _ fun point here => ?_
    show exit point = SFinite.bind (keepAll (Phrase.ret value) (Safe.ret valueSafe) point)
      (Hom.comp (SFinite.extend exit') (Hom.comp (SFinite.unit _) dropMiddle))
    unfold keepAll
    rw [kept_ret value _ valueSafe (Hom.identity _) point, SFinite.pure_bind]
    show exit point = SFinite.bind (SFinite.pure _
      (Safe.Meaning.meaning value valueSafe point, point.2)) exit'
    rw [SFinite.pure_bind]
    exact (exitAt point here).symm
  · rw [law_bind R _ residualSafe judgment.residualSafe (Safe.ret valueSafe) residual]
    refine concentrated_bind (judgment.keeps residual holds) fun result here => ?_
    show SFinite.Concentrated (law (Phrase.ret value) (Safe.ret valueSafe) (result, residual)) _
    rw [law_ret value _ valueSafe]
    exact SFinite.concentrated_pure _ (keepsAt (result, residual) here)

end Returning

end RePPL.Inference.Marginal
