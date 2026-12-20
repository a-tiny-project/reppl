module

public import RePPL.Inference.Marginal.Case
public import RePPL.Ch.Meaning.Fold.Rule

@[expose] public section

set_option autoImplicit false

/-! # Loop: the judgment at a monadic fold

`Marg.foldM_prefix`, stated at prefixes of the list the residual reads. The
read-back family `F` is one morphism of the list value beside the residual's
state and environment, so a belief that depends on the rows already seen is
one exit. The step's square is asked only where that list holds the row,
from the prefix's family to the extended prefix's, at a predicate `Good` of
the prefix and the rest.

The prefix form weakens where the step's square and keeping are asked, not
its safety: the source's and residual's steps are still safe everywhere.

The proof is `Square.Commutes.foldM_guarded` at the residual's environment,
over the source's steps carrying the environment (`carried`) and the
residual's step kernels, read through `Fold.Rule.foldM_embed`.

Forms of the rule, each an instance: `Marg.foldM_on` (one family, rows in a
domain), `Marg.foldM` (the step as a judgment, by `Marg.step_square`) and
`Marg.foldM_every` (at every row).
-/

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square

variable {Γ Δ : Ctx} {A B E S S' : Ty} {g h : Grade}

/-- A step's new state beside the environment, its row and old state dropped. -/
noncomputable def dropRow : Hom (environment (S :: E :: S :: Γ)) (environment (S :: Γ)) :=
  Space.pair (Space.first _ _)
    (Hom.comp (Space.second _ _) (Hom.comp (Space.second _ _) (Space.second _ _)))

/-- The step at a row as a kernel of the state beside the environment, which it
carries unchanged. -/
noncomputable def carried (step : Code (E :: S :: Γ) g S) (stepSafe : Safe step Measure.Set.univ)
    (row : (space E).Carrier) :
    Hom (environment (S :: Γ)) (SFinite.object (environment (S :: Γ))) :=
  Hom.comp (kept step stepSafe dropRow)
    (Space.pair (Hom.constant (environment (S :: Γ)) (space E) row)
      (Hom.identity (environment (S :: Γ))))

/-- The carried steps over a list are the fold's rest beside the environment. -/
theorem kernel_carried (step : Code (E :: S :: Γ) g S) (stepSafe : Safe step Measure.Set.univ)
    (rows : List (space E).Carrier) (state : (space S).Carrier) (input : (environment Γ).Carrier) :
    FirstOrder.Fold.kernel (carried step stepSafe) rows (state, input) =
      SFinite.bind (Fold.Rule.Fold.rest step stepSafe input rows state)
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.identity (space S)) (Hom.constant (space S) (environment Γ) input))) := by
  induction rows generalizing state with
  | nil =>
      rw [FirstOrder.Fold.kernel_nil_apply]
      show _ = SFinite.bind (SFinite.pure (space S) state) _
      rw [SFinite.pure_bind]
      rfl
  | cons row rows holds =>
      rw [FirstOrder.Fold.kernel_cons_apply, Fold.Rule.Fold.rest_cons]
      change SFinite.bind (kept step stepSafe dropRow (row, state, input)) _ = _
      rw [kept_apply, SFinite.bind_assoc, SFinite.bind_assoc]
      exact SFinite.bind_congr rfl fun result => (SFinite.pure_bind _ _).trans (holds result)

theorem law_foldM {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {ys : Val Γ (.list E)}
    (safe : Safe (Code.foldM initial step ys) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (input : (environment Γ).Carrier) :
    law (Code.foldM initial step ys) safe input =
      SFinite.bind (law initial initialSafe input)
        (Fold.Rule.Fold.rest step stepSafe input
          (FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input))) :=
  Fold.Rule.foldM_embed initial step ys safe initialSafe stepSafe ysSafe input

/-- A loop keeping its state and environment is its start keeping them, then
the carried steps over the list it reads. -/
theorem kept_foldM {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {ys : Val Γ (.list E)}
    (safe : Safe (Code.foldM initial step ys) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (input : (environment Γ).Carrier)
    (rows : List (space E).Carrier)
    (reads : FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input) = rows) :
    kept (Code.foldM initial step ys) safe (Hom.identity _) input =
      SFinite.bind (kept initial initialSafe (Hom.identity _) input)
        (FirstOrder.Fold.kernel (carried step stepSafe) rows) := by
  rw [kept_apply, kept_apply, law_foldM safe initialSafe stepSafe ysSafe, reads,
    SFinite.bind_assoc, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun state =>
    (kernel_carried step stepSafe rows state input).symm.trans (SFinite.pure_bind _ _).symm

/-- A family of the residual's state and environment, at one environment. -/
noncomputable def fixedAt {X : Space.{0, 0} SFinite.realSource}
    (F : Hom (environment (S' :: Δ)) X) (residual : (environment Δ).Carrier) : Hom (space S') X :=
  Hom.comp F (Space.pair (Hom.identity (space S')) (Hom.constant (space S') (environment Δ) residual))

/-- A family indexed by a list value, at one list. -/
noncomputable def atList {Y X : Space.{0, 0} SFinite.realSource}
    (F : Hom (Space.product (space (.list E)) Y) X) (rows : List (space E).Carrier) : Hom Y X :=
  Hom.comp F (Space.pair (Hom.constant Y (space (.list E)) (FirstOrder.List.encode rows))
    (Hom.identity Y))

/-- A family indexed by a list value, at the list the residual reads. -/
noncomputable def atRows {X : Space.{0, 0} SFinite.realSource}
    (F : Hom (Space.product (space (.list E)) (environment (S' :: Δ))) X)
    (ys' : Val Δ (.list E)) (safe : Safe ys' Measure.Set.univ) : Hom (environment (S' :: Δ)) X :=
  Hom.comp F (Space.pair (Hom.comp (Safe.Meaning.meaning ys' safe) (Space.second _ _))
    (Hom.identity _))

/-- The residual's carried step, followed by a family, is its law at the row,
followed by the family at the same environment. -/
theorem carried_bind (step' : Code (E :: S' :: Δ) h S') (safe : Safe step' Measure.Set.univ)
    (row : (space E).Carrier) (state : (space S').Carrier) (residual : (environment Δ).Carrier)
    {X : Space.{0, 0} SFinite.realSource} (after : Hom (environment (S' :: Δ)) (SFinite.object X)) :
    SFinite.bind (carried step' safe row (state, residual)) after =
      SFinite.bind (law step' safe (row, state, residual)) (fixedAt after residual) := by
  show SFinite.bind (kept step' safe dropRow (row, state, residual)) after = _
  rw [kept_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun result => SFinite.pure_bind _ after

/-- A residual keeping its environment, followed by a family, is its law
followed by the family at that environment. -/
theorem keepAll_bind_fixed (R : Code Δ h S') (safe : Safe R Measure.Set.univ)
    (residual : (environment Δ).Carrier) {X : Space.{0, 0} SFinite.realSource}
    (after : Hom (environment (S' :: Δ)) (SFinite.object X)) :
    SFinite.bind (keepAll R safe residual) after =
      SFinite.bind (law R safe residual) (fixedAt after residual) := by
  rw [kept_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun result => SFinite.pure_bind _ after

/-- **Loop.** One family `F` of the list value beside the residual's state and
environment, read at each prefix (`atList`), and a predicate `Good` of the
prefix, the rest, and the residual's state and environment. The start keeps
the source's state and environment, is read back by the empty prefix's family,
and keeps within `Good` of nothing visited and the list the residual reads.
Wherever that list holds a row after a prefix, the source's step at the row,
carrying the environment, commutes with the residual's from the prefix's family
to the extended prefix's at `Good` of the prefix and the rest, and the
residual's step at the row keeps within `Good` of the extended prefix and what
remains. Then the loop keeps its state and environment, is read back by the
family at the list the residual reads (`atRows`), and keeps within `Good` of
that list and nothing remaining. -/
theorem Marg.foldM_prefix {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {ys : Val Γ (.list E)}
    {initial' : Code Δ h S'} {step' : Code (E :: S' :: Δ) h S'} {ys' : Val Δ (.list E)}
    {F : Hom (Space.product (space (.list E)) (environment (S' :: Δ)))
      (SFinite.object (environment (S :: Γ)))}
    {Good : List (space E).Carrier → List (space E).Carrier →
      (environment (S' :: Δ)).Carrier → Prop}
    (ysSafe : Safe ys Measure.Set.univ) (ysSafe' : Safe ys' Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (start : Marg P entry initial (Hom.identity _) initial' (atList F [])
      fun point => Good [] (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' point.2)) point)
    (square : ∀ visited y remaining point,
      FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' point.2) = visited ++ y :: remaining →
      Good visited (y :: remaining) point →
      Commutes (atList F visited) (carried step stepSafe y) (carried step' stepSafe' y)
        (atList F (visited ++ [y])) point)
    (keeps : ∀ visited y remaining point,
      FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' point.2) = visited ++ y :: remaining →
      Good visited (y :: remaining) point →
      SFinite.Concentrated (law step' stepSafe' (y, point))
        fun result => Good (visited ++ [y]) remaining (result, point.2))
    (reads : Shares P entry (Safe.Meaning.meaning ys ysSafe) (Safe.Meaning.meaning ys' ysSafe')) :
    Marg P entry (Code.foldM initial step ys) (Hom.identity _) (Code.foldM initial' step' ys')
      (atRows F ys' ysSafe')
      fun point => Good (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' point.2)) [] point := by
  have sourceSafe := Fold.Rule.Fold.foldM_safe start.sourceSafe stepSafe ysSafe
  have residualSafe := Fold.Rule.Fold.foldM_safe start.residualSafe stepSafe' ysSafe'
  have folds : ∀ residual state,
      Good [] (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual)) (state, residual) →
      Commutes (fixedAt (atList F []) residual)
          (FirstOrder.Fold.kernel (carried step stepSafe)
            (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual)))
          (Fold.Rule.Fold.rest step' stepSafe' residual
            (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual)))
          (fixedAt (atList F (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual)))
            residual) state ∧
        SFinite.Concentrated (Fold.Rule.Fold.rest step' stepSafe' residual
            (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual)) state)
          fun result => Good (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual)) []
            (result, residual) := fun residual state good =>
    Commutes.foldM_guarded (family := fun visited => fixedAt (atList F visited) residual)
      (step := carried step stepSafe) (target := Fold.Rule.Fold.stepKernel step' stepSafe' residual)
      (Good := fun visited remaining state => Good visited remaining (state, residual))
      (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual))
      (fun visited y remaining state path good => by
        have commutes := square visited y remaining (state, residual) path good
        unfold Commutes at commutes ⊢
        exact commutes.trans (carried_bind step' stepSafe' y state residual _))
      (fun visited y remaining state path good => keeps visited y remaining (state, residual) path good)
      _ [] state (List.nil_append _).symm good
  refine ⟨sourceSafe, residualSafe, fun residual holds => ?_, fun residual holds => ?_⟩
  · unfold Commutes
    rw [reads residual holds _
        (Hom.comp (SFinite.extend (FirstOrder.Fold.kernel (carried step stepSafe)
          (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual))))
          (kept initial start.sourceSafe (Hom.identity _)))
        fun input same => kept_foldM sourceSafe start.sourceSafe stepSafe ysSafe input _
          (congrArg FirstOrder.List.decode same),
      ← SFinite.bind_assoc]
    have started := start.commutes residual holds
    unfold Commutes at started
    rw [started, SFinite.bind_assoc, keepAll_bind_fixed, keepAll_bind_fixed,
      law_foldM residualSafe start.residualSafe stepSafe' ysSafe', SFinite.bind_assoc]
    refine start.keeps residual holds _ _ fun state good => Eq.trans (folds residual state good).1 ?_
    refine SFinite.bind_congr rfl fun result => ?_
    show F (FirstOrder.List.encode (FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual)),
        (result, residual)) = F (Safe.Meaning.meaning ys' ysSafe' residual, (result, residual))
    rw [FirstOrder.List.encode_decode]
  · rw [law_foldM residualSafe start.residualSafe stepSafe' ysSafe']
    exact concentrated_bind (start.keeps residual holds) fun state good => (folds residual state good).2

section Forms

/-- **Loop, one family and rows in a domain.** `Marg.foldM_prefix` with the
family and the invariant not reading the prefix, and `Good` the invariant with
the rest in `ok`. The step's square and the residual step's keeping are asked
at every row in `ok`, and at valid environments every row of the list is in
`ok`. -/
theorem Marg.foldM_on {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {ys : Val Γ (.list E)}
    {initial' : Code Δ h S'} {step' : Code (E :: S' :: Δ) h S'} {ys' : Val Δ (.list E)}
    {F : Hom (environment (S' :: Δ)) (SFinite.object (environment (S :: Γ)))}
    {invariant : (environment (S' :: Δ)).Carrier → Prop} {ok : (space E).Carrier → Prop}
    (ysSafe : Safe ys Measure.Set.univ) (ysSafe' : Safe ys' Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (start : Marg P entry initial (Hom.identity _) initial' F invariant)
    (squareAt : ∀ row, ok row → ∀ point, invariant point →
      Commutes F (carried step stepSafe row) (carried step' stepSafe' row) F point)
    (keepsAt : ∀ row, ok row → ∀ point, invariant point →
      SFinite.Concentrated (law step' stepSafe' (row, point)) fun result => invariant (result, point.2))
    (reads : Shares P entry (Safe.Meaning.meaning ys ysSafe) (Safe.Meaning.meaning ys' ysSafe'))
    (rowsOk : ∀ residual, P residual →
      ∀ row ∈ FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual), ok row) :
    Marg P entry (Code.foldM initial step ys) (Hom.identity _) (Code.foldM initial' step' ys') F
      invariant :=
  ((Marg.foldM_prefix (F := Hom.comp F (Space.second _ _))
      (Good := fun _ remaining point => invariant point ∧ ∀ row ∈ remaining, ok row)
      ysSafe ysSafe' stepSafe stepSafe'
      ⟨start.sourceSafe, start.residualSafe,
        fun residual holds => Eq.trans (start.commutes residual holds)
          (SFinite.bind_congr rfl fun _ => rfl),
        fun residual holds => RePPL.Ch.Meaning.Square.concentrated_mono (start.keeps residual holds)
          fun _ here => ⟨here, rowsOk residual holds⟩⟩
      (fun _ y _ point _ good => by
        have commutes := squareAt y (good.2 y (by simp)) point good.1
        unfold Commutes at commutes ⊢
        exact commutes.trans (SFinite.bind_congr rfl fun _ => rfl))
      (fun _ y _ point _ good => RePPL.Ch.Meaning.Square.concentrated_mono (keepsAt y (good.2 y (by simp)) point good.1)
        fun _ here => ⟨here, fun row mem => good.2 row (by simp [mem])⟩)
      reads).strengthen (fun _ holds => holds) fun _ _ here => here.1).exit_congr fun _ _ => rfl

/-- A step judged at a row and a residual state and environment, entered by `F`
with the row beside it, keeping the new state and environment and read back by
`F'` after the drop where it keeps, commutes from `F` to `F'` there. -/
theorem Marg.step_square {step : Code (E :: S :: Γ) g S} {step' : Code (E :: S' :: Δ) h S'}
    {F F' : Hom (environment (S' :: Δ)) (SFinite.object (environment (S :: Γ)))}
    {pre : (environment (E :: S' :: Δ)).Carrier → Prop}
    {stepEntry : Hom (environment (E :: S' :: Δ)) (SFinite.object (environment (E :: S :: Γ)))}
    {stepExit : Hom (environment (S' :: E :: S' :: Δ)) (SFinite.object (environment (S :: Γ)))}
    {stepKeeps : (environment (S' :: E :: S' :: Δ)).Carrier → Prop}
    (each : Marg pre stepEntry step dropRow step' stepExit stepKeeps)
    (row : (space E).Carrier) (point : (environment (S' :: Δ)).Carrier) (holds : pre (row, point))
    (entryAt : stepEntry (row, point) = SFinite.bind (F point) (beside row))
    (exitAt : ∀ inner, stepKeeps inner → stepExit inner = F' (dropRow inner)) :
    Commutes F (carried step each.sourceSafe row) (carried step' each.residualSafe row) F' point :=
  commutes_arm (arm := kept step each.sourceSafe dropRow) point row rfl entryAt
    (each.commutes (row, point) holds)
    (each.keepsAll (row, point) holds) exitAt
    (kept_comp step' each.residualSafe (Hom.identity _) dropRow (row, point))

/-- **Loop, the step as a judgment.** `Marg.foldM_on` with each row's square
from `Marg.step_square`. The step is judged only at rows in `ok`, which at
valid environments hold every row of the list. -/
theorem Marg.foldM {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {ys : Val Γ (.list E)}
    {initial' : Code Δ h S'} {step' : Code (E :: S' :: Δ) h S'} {ys' : Val Δ (.list E)}
    {F : Hom (environment (S' :: Δ)) (SFinite.object (environment (S :: Γ)))}
    {invariant : (environment (S' :: Δ)).Carrier → Prop} {ok : (space E).Carrier → Prop}
    {stepEntry : Hom (environment (E :: S' :: Δ)) (SFinite.object (environment (E :: S :: Γ)))}
    {stepExit : Hom (environment (S' :: E :: S' :: Δ)) (SFinite.object (environment (S :: Γ)))}
    {stepKeeps : (environment (S' :: E :: S' :: Δ)).Carrier → Prop}
    (ysSafe : Safe ys Measure.Set.univ) (ysSafe' : Safe ys' Measure.Set.univ)
    (start : Marg P entry initial (Hom.identity _) initial' F invariant)
    (each : Marg (fun (point : (environment (E :: S' :: Δ)).Carrier) => invariant point.2 ∧ ok point.1)
      stepEntry step dropRow step' stepExit stepKeeps)
    (reads : Shares P entry (Safe.Meaning.meaning ys ysSafe) (Safe.Meaning.meaning ys' ysSafe'))
    (rowsOk : ∀ residual, P residual →
      ∀ row ∈ FirstOrder.List.decode (Safe.Meaning.meaning ys' ysSafe' residual), ok row)
    (entryAt : ∀ row point, ok row → invariant point →
      stepEntry (row, point) = SFinite.bind (F point) (beside row))
    (exitAt : ∀ point, stepKeeps point → stepExit point = F (dropRow point))
    (keepsAt : ∀ point, stepKeeps point → invariant (dropRow point)) :
    Marg P entry (Code.foldM initial step ys) (Hom.identity _) (Code.foldM initial' step' ys') F
      invariant :=
  Marg.foldM_on ysSafe ysSafe' each.sourceSafe each.residualSafe start
    (fun row inside point holds => Marg.step_square each row point ⟨holds, inside⟩
      (entryAt row point inside holds) exitAt)
    (fun row inside point holds => RePPL.Ch.Meaning.Square.concentrated_mono (each.keeps (row, point) ⟨holds, inside⟩)
      fun result here => keepsAt (result, row, point) here)
    reads rowsOk

/-- **Loop at every row.** The step judged at every row value: `Marg.foldM` at
`ok := fun _ => True`. -/
theorem Marg.foldM_every {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {ys : Val Γ (.list E)}
    {initial' : Code Δ h S'} {step' : Code (E :: S' :: Δ) h S'} {ys' : Val Δ (.list E)}
    {F : Hom (environment (S' :: Δ)) (SFinite.object (environment (S :: Γ)))}
    {invariant : (environment (S' :: Δ)).Carrier → Prop}
    {stepEntry : Hom (environment (E :: S' :: Δ)) (SFinite.object (environment (E :: S :: Γ)))}
    {stepExit : Hom (environment (S' :: E :: S' :: Δ)) (SFinite.object (environment (S :: Γ)))}
    {stepKeeps : (environment (S' :: E :: S' :: Δ)).Carrier → Prop}
    (ysSafe : Safe ys Measure.Set.univ) (ysSafe' : Safe ys' Measure.Set.univ)
    (start : Marg P entry initial (Hom.identity _) initial' F invariant)
    (each : Marg (fun (point : (environment (E :: S' :: Δ)).Carrier) => invariant point.2)
      stepEntry step dropRow step' stepExit stepKeeps)
    (reads : Shares P entry (Safe.Meaning.meaning ys ysSafe) (Safe.Meaning.meaning ys' ysSafe'))
    (entryAt : ∀ row point, invariant point →
      stepEntry (row, point) = SFinite.bind (F point) (beside row))
    (exitAt : ∀ point, stepKeeps point → stepExit point = F (dropRow point))
    (keepsAt : ∀ point, stepKeeps point → invariant (dropRow point)) :
    Marg P entry (Code.foldM initial step ys) (Hom.identity _) (Code.foldM initial' step' ys') F
      invariant :=
  Marg.foldM (ok := fun _ => True) ysSafe ysSafe' start
    (each.strengthen (fun _ holds => holds.1) fun _ _ here => here) reads
    (fun _ _ _ _ => trivial) (fun row point _ holds => entryAt row point holds) exitAt keepsAt

end Forms

end RePPL.Inference.Marginal
