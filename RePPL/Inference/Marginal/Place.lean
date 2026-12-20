module

public import RePPL.Inference.Marginal.Marg

@[expose] public section

set_option autoImplicit false

/-! # Place: the judgment moved to larger contexts

`Marg.placeOn`. A judgment between `M : Code Γ g A` and `R : Code Δ h B`
holds at larger contexts, beside a remainder the step does not touch. The
remainder is drawn on entry at the step's source and on exit at what the
step kept, and it may depend on them: the step must keep the remainder's
law (`preserves`), which is weaker than the remainder being independent.
The programs at the larger contexts are any whose laws factor through the
maps of environments (`Factors`), and what the larger source keeps is
assembled from the remainder and the step's keep.

Framing beside untouched variables, renaming, substitution into the
residual, and forgetting are its instances.

The proof: at a source environment the remainder's draw commutes past the
step's source, the step's square applies, and both sides assemble.
-/

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square

section Points

variable {X Y Z : Space.{0, 0} SFinite.realSource}

theorem comp_at (second : Hom Y Z) (first : Hom X Y) (point : X.Carrier) :
    Hom.comp second first point = second (first point) := rfl

theorem unit_at (point : X.Carrier) : SFinite.unit X point = SFinite.pure X point := rfl

theorem extend_at (kernel : Hom X (SFinite.object Y)) (law : SFinite.Law X) :
    SFinite.extend kernel law = SFinite.bind law kernel := rfl

theorem pair_at (first : Hom X Y) (second : Hom X Z) (point : X.Carrier) :
    Space.pair first second point = (first point, second point) := rfl

theorem constant_at (value : Y.Carrier) (point : X.Carrier) :
    Hom.constant X Y value point = value := rfl

theorem identity_at (point : X.Carrier) : Hom.identity X point = point := rfl

end Points

section Placed

variable {Γ Γ₀ Γ' Δ Δ' : Ctx} {A B : Ty} {g h g' h' : Grade} {K K' : Space.{0, 0} SFinite.realSource}

/-- A point kept beside a draw from a kernel at it. -/
noncomputable def drawBeside {X Z : Space.{0, 0} SFinite.realSource} (child : Hom X (SFinite.object Z)) :
    Hom X (SFinite.object (Space.product X Z)) :=
  SFinite.bindContext child (SFinite.unit _)

/-- At a fixed residual environment, the remainder drawn by `restOut` at what
was kept, assembled with it. -/
noncomputable def afterRest (restOut : Hom (Space.product K (environment Δ')) (SFinite.object (environment Γ₀)))
    (assemble : Hom (Space.product (environment Γ₀) K) K') (residual : (environment Δ').Carrier) :
    Hom K (SFinite.object K') :=
  SFinite.bindContext (Hom.comp restOut (Space.pair (Hom.identity K) (Hom.constant K _ residual)))
    (Hom.comp (SFinite.unit K') (Hom.comp assemble (Space.swap K (environment Γ₀))))

/-- The exit of a placed leaf: the leaf's exit at the pulled residual, then the
remainder drawn at what it drew, assembled with it. -/
noncomputable def placedExit (exit : Hom (environment (B :: Δ)) (SFinite.object K))
    (pullR : Hom (environment Δ') (environment Δ))
    (restOut : Hom (Space.product K (environment Δ')) (SFinite.object (environment Γ₀)))
    (assemble : Hom (Space.product (environment Γ₀) K) K') :
    Hom (environment (B :: Δ')) (SFinite.object K') :=
  SFinite.bindContext (Hom.comp exit (Space.productMap (Hom.identity (space B)) pullR))
    (SFinite.bindContext
      (Hom.comp restOut (Space.pair (Space.second (environment (B :: Δ')) K)
        (Hom.comp (Space.second (space B) (environment Δ')) (Space.first (environment (B :: Δ')) K))))
      (Hom.comp (SFinite.unit K')
        (Hom.comp assemble
          (Space.pair (Space.second (Space.product (environment (B :: Δ')) K) (environment Γ₀))
            (Hom.comp (Space.second (environment (B :: Δ')) K)
              (Space.first (Space.product (environment (B :: Δ')) K) (environment Γ₀)))))))

theorem afterRest_apply (restOut : Hom (Space.product K (environment Δ')) (SFinite.object (environment Γ₀)))
    (assemble : Hom (Space.product (environment Γ₀) K) K') (residual : (environment Δ').Carrier)
    (kept : K.Carrier) :
    afterRest restOut assemble residual kept =
      SFinite.bind (restOut (kept, residual))
        (Hom.comp (SFinite.unit K')
          (Hom.comp assemble (Space.pair (Hom.identity _) (Hom.constant _ K kept)))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

theorem placedExit_apply (exit : Hom (environment (B :: Δ)) (SFinite.object K))
    (pullR : Hom (environment Δ') (environment Δ))
    (restOut : Hom (Space.product K (environment Δ')) (SFinite.object (environment Γ₀)))
    (assemble : Hom (Space.product (environment Γ₀) K) K')
    (result : (space B).Carrier) (residual : (environment Δ').Carrier) :
    placedExit exit pullR restOut assemble (result, residual) =
      SFinite.bind (exit (result, pullR residual)) (afterRest restOut assemble residual) := by
  rw [placedExit, SFinite.bindContext_apply]
  refine SFinite.bind_congr rfl fun drawn => ?_
  rw [afterRest_apply, Space.curry_apply, SFinite.bindContext_apply]
  exact SFinite.bind_congr rfl fun _ => rfl

/-- The leaf's source kept, assembled with a remainder beside it. -/
noncomputable def keptAssembled (M : Code Γ g A) (safe : Safe M Measure.Set.univ)
    (keep : Hom (environment (A :: Γ)) K) (assemble : Hom (Space.product (environment Γ₀) K) K') :
    Hom (Space.product (environment Γ) (environment Γ₀)) (SFinite.object K') :=
  SFinite.bindContext (Hom.comp (kept M safe keep) (Space.first _ _))
    (Hom.comp (SFinite.unit K') (Hom.comp assemble
      (Space.pair (Hom.comp (Space.second _ _) (Space.first _ K)) (Space.second _ K))))

theorem keptAssembled_apply (M : Code Γ g A) (safe : Safe M Measure.Set.univ)
    (keep : Hom (environment (A :: Γ)) K) (assemble : Hom (Space.product (environment Γ₀) K) K')
    (source : (environment Γ).Carrier) (rest : (environment Γ₀).Carrier) :
    keptAssembled M safe keep assemble (source, rest) =
      SFinite.bind (kept M safe keep source)
        (Hom.comp (SFinite.unit K') (Hom.comp assemble
          (Space.pair (Hom.constant K _ rest) (Hom.identity K)))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

/-- **Placement.** A judgment at its own contexts holds at larger ones, beside
a remainder that may depend on the leaf's source. The source environment reads
the leaf's source context through `front` and the remainder through `back`;
the residual environment reads the leaf's residual context through `pullR`.
On entry the remainder is drawn by `restIn` at the leaf's source and the
residual; on exit by `restOut` at what the leaf kept and the residual. `lifts`
says the entry is the leaf's entry with the remainder drawn beside it;
`preserves` says the leaf's source keeps the remainder's law; `assemble`
rebuilds what the larger source keeps.
Proof: at a source environment the remainder's draw commutes past the leaf's
source, the leaf's square applies, and both sides assemble. -/
theorem Marg.placeOn {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K} {R : Code Δ h B}
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (leaf : Marg P entry M keep R exit Q)
    (front : Hom (environment Γ') (environment Γ)) (back : Hom (environment Γ') (environment Γ₀))
    (pullR : Hom (environment Δ') (environment Δ))
    (restIn : Hom (Space.product (environment Γ) (environment Δ')) (SFinite.object (environment Γ₀)))
    (restOut : Hom (Space.product K (environment Δ')) (SFinite.object (environment Γ₀)))
    (preserves : ∀ residual, P (pullR residual) →
      SFinite.Concentrated (entry (pullR residual)) fun source =>
        SFinite.Concentrated (kept M leaf.sourceSafe keep source) fun keptPoint =>
          restOut (keptPoint, residual) = restIn (source, residual))
    (assemble : Hom (Space.product (environment Γ₀) K) K')
    {keep' : Hom (environment (A :: Γ')) K'}
    (assembles : ∀ result source, assemble (back source, keep (result, front source)) = keep' (result, source))
    {M' : Code Γ' g' A} {R' : Code Δ' h' B}
    (sourceSafe : Safe M' Measure.Set.univ) (residualSafe : Safe R' Measure.Set.univ)
    (sourceFactors : Factors M' M front) (residualFactors : Factors R' R pullR)
    (entry' : Hom (environment Δ') (SFinite.object (environment Γ')))
    (lifts : ∀ residual, P (pullR residual) →
      SFinite.bind (entry' residual)
          (Hom.comp (SFinite.unit (Space.product (environment Γ) (environment Γ₀))) (Space.pair front back)) =
        SFinite.bind (entry (pullR residual))
          (drawBeside (Hom.comp restIn (Space.pair (Hom.identity (environment Γ))
            (Hom.constant (environment Γ) (environment Δ') residual))))) :
    Marg (fun residual => P (pullR residual)) entry' M' keep' R' (placedExit exit pullR restOut assemble)
      (fun point : (environment (B :: Δ')).Carrier => Q (point.1, pullR point.2)) := by
  refine ⟨sourceSafe, residualSafe, fun residual holds => ?_, fun residual holds => ?_⟩
  · unfold Commutes
    have sourceAt : ∀ source, kept M' sourceSafe keep' source =
        SFinite.bind (kept M leaf.sourceSafe keep (front source))
          (Hom.comp (SFinite.unit K') (Hom.comp assemble
            (Space.pair (Hom.constant K _ (back source)) (Hom.identity K)))) := by
      intro source
      rw [kept_apply, sourceFactors sourceSafe leaf.sourceSafe source, kept_apply, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun result => ?_
      simp only [comp_at, unit_at, extend_at, pair_at, constant_at, identity_at, SFinite.pure_bind]
      exact congrArg (SFinite.pure K') (assembles result source).symm
    have leafSquare := leaf.commutes _ holds
    unfold Commutes at leafSquare
    calc SFinite.bind (entry' residual) (kept M' sourceSafe keep')
        = SFinite.bind (SFinite.bind (entry' residual)
            (Hom.comp (SFinite.unit (Space.product (environment Γ) (environment Γ₀))) (Space.pair front back)))
            (keptAssembled M leaf.sourceSafe keep assemble) := by
          rw [SFinite.bind_assoc]
          refine SFinite.bind_congr rfl fun source => ?_
          simp only [comp_at, unit_at, extend_at, pair_at, SFinite.pure_bind]
          rw [sourceAt, keptAssembled_apply]
      _ = SFinite.bind (entry (pullR residual))
            (Hom.comp (SFinite.extend (afterRest restOut assemble residual)) (kept M leaf.sourceSafe keep)) := by
          rw [lifts residual holds, SFinite.bind_assoc]
          refine preserves residual holds _ _ fun source inner => ?_
          simp only [comp_at, extend_at]
          rw [drawBeside, SFinite.bindContext_apply, SFinite.bind_assoc]
          calc _ = SFinite.bind (restIn (source, residual))
                  (SFinite.bindContext (Hom.constant _ (SFinite.object K) (kept M leaf.sourceSafe keep source))
                    (Hom.comp (SFinite.unit K') assemble)) :=
                SFinite.bind_congr rfl fun rest => by
                  simp only [comp_at, extend_at, Space.curry_apply, unit_at, SFinite.pure_bind]
                  rw [keptAssembled_apply, SFinite.bindContext_apply]
                  exact SFinite.bind_congr rfl fun _ => rfl
            _ = _ := SFinite.bind_comm _ _ _
            _ = _ := inner _ _ fun keptPoint here => by
                  rw [SFinite.bindContext_apply, afterRest_apply, here]
                  exact SFinite.bind_congr rfl fun _ => rfl
      _ = SFinite.bind (SFinite.bind (keepAll R leaf.residualSafe (pullR residual)) exit)
            (afterRest restOut assemble residual) := by
          rw [← leafSquare, SFinite.bind_assoc]
      _ = _ := by
          unfold keepAll
          rw [kept_apply, kept_apply, residualFactors residualSafe leaf.residualSafe residual]
          simp only [SFinite.bind_assoc]
          refine SFinite.bind_congr rfl fun result => ?_
          simp only [comp_at, unit_at, extend_at, pair_at, constant_at, identity_at, SFinite.pure_bind]
          rw [placedExit_apply]
  · rw [residualFactors residualSafe leaf.residualSafe residual]
    exact leaf.keeps _ holds

end Placed

end RePPL.Inference.Marginal
