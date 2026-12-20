module

public import RePPL.Inference.Marginal.Loop
public import RePPL.Ch.Meaning.FirstOrder.Weight

@[expose] public section

set_option autoImplicit false

/-! # Beliefs as data

A hand derivation with `Marg`'s kernel-valued entry and exit owes a kernel
equation at every step. `Drawn L S X` is a belief with that structure given
once: a law of latents `L` at the residual point, and the source point read
off the latents and the residual point. Its `entry` is the kernel `Marg`
takes. Each rule here has such beliefs before and after, and asks only what is
local to the step: what the source's law is at the point the latents read.

* **Pass** `Marg.pass`: the law reads no latent, so the residual runs the
  code and the latents wait (`SFinite.bind_comm`).
* **Alias** `Marg.alias`: a returned value is one more read.
* **Defer** `Marg.delay`: a draw from a family at a residual value and the
  latents is one more latent; the residual returns the value.
* **Absorb** `Drawn.score_entry`, for `Marg.of_score`: a score reweights the
  latents, and a conjugacy fact says the reweighted law is a residual weight
  times another law at a residual value. `absorb_under` carries one family's
  fact beneath whatever is drawn after it.
* **Force, of a part** `Marg.realize`, from `Marg.force`: the residual draws
  a value the latents determine and the latents keep their law given it
  (`Drawn.realize`). The premise is on the value and the latents together:
  the latents' law alone does not say the value drawn is the one they read.
* **Close** `Marg.close`: at a block's end the belief is restated over fewer
  latents and a base of the residual point (`Drawn.entry_map`). Forgetting a
  latent must leave the remaining cells' law unchanged (the `cells` premise),
  so a latent forgotten has mass one: a weight cannot leave the belief this
  way.
* **Loop** `Marg.loop` and **Branch** `Marg.branch`: `Marg.foldM_every` and
  `Marg.cases` with one belief as the invariant or the join. The body starts
  from it with the bound value beside it (`Drawn.pass`) and ends at it with
  that value dropped, which `Marg.close` gives. `Drawn.shares` is the premise
  that the list or the scrutinee reads no latent.
* **Readback** `Marg.read`: from nothing delayed, the source is the residual
  followed by the cells and the read.

The latents' law is one kernel: independence between cells is not assumed, so
a cell may be drawn from the cells before it. A belief has mass one when its
cells do (`Drawn.belief`), which is what `Marg.carries` asks.
-/

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square

variable {Γ Δ : Ctx} {A B : Ty} {g h : Grade}

/-- **A belief as data.** Latents drawn at the residual point, and the source
point read off what was drawn and the residual point. -/
structure Drawn (L S X : Space.{0, 0} SFinite.realSource) where
  cells : Hom S (SFinite.object L)
  read : Hom (Space.product L S) X

/-- One more latent: a draw from a family at a head and the latents, kept
before them. -/
noncomputable def grown {T S L Z : Space.{0, 0} SFinite.realSource}
    (family : Hom (Space.product T L) (SFinite.object Z)) :
    Hom (Space.product (Space.product T S) L) (SFinite.object (Space.product Z L)) :=
  SFinite.bindContext
    (Hom.comp family (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))

theorem grown_apply {T S L Z : Space.{0, 0} SFinite.realSource}
    (family : Hom (Space.product T L) (SFinite.object Z)) (head : T.Carrier) (residual : S.Carrier)
    (latent : L.Carrier) :
    grown family ((head, residual), latent) =
      SFinite.bind (family (head, latent))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (Hom.constant _ _ latent))) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

namespace Drawn

variable {L S X Y : Space.{0, 0} SFinite.realSource}

/-- The read at a fixed residual point. -/
noncomputable def readAt (d : Drawn L S X) (residual : S.Carrier) : Hom L X :=
  Hom.comp d.read (Space.pair (Hom.identity _) (Hom.constant _ _ residual))

/-- The belief's law: draw the latents, read the source point. -/
noncomputable def entry (d : Drawn L S X) : Hom S (SFinite.object X) :=
  SFinite.bindContext d.cells (Hom.comp (SFinite.unit X) (Hom.comp d.read (Space.swap S L)))

theorem entry_apply (d : Drawn L S X) (residual : S.Carrier) :
    d.entry residual =
      SFinite.bind (d.cells residual) (Hom.comp (SFinite.unit X) (d.readAt residual)) :=
  (SFinite.bindContext_apply _ _ _).trans (SFinite.bind_congr rfl fun _ => rfl)

theorem bind_entry (d : Drawn L S X) (kernel : Hom X (SFinite.object Y)) (residual : S.Carrier) :
    SFinite.bind (d.entry residual) kernel =
      SFinite.bind (d.cells residual) (Hom.comp kernel (d.readAt residual)) := by
  rw [d.entry_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun latent => SFinite.pure_bind (d.readAt residual latent) kernel

/-- Nothing delayed. -/
noncomputable def same (S : Space.{0, 0} SFinite.realSource) :
    Drawn (Space.terminal SFinite.realSource) S S where
  cells := Hom.comp (SFinite.unit _) (Hom.constant _ _ ())
  read := Space.second _ _

theorem same_entry (S : Space.{0, 0} SFinite.realSource) (residual : S.Carrier) :
    (same S).entry residual = SFinite.pure S residual := by
  rw [entry_apply]
  show SFinite.bind (SFinite.pure (Space.terminal SFinite.realSource) ()) _ = _
  rw [SFinite.pure_bind]
  rfl

/-- A belief whose cells have mass one has mass one. -/
theorem belief (d : Drawn L S X) {holds : S.Carrier → Prop} (cells : Belief d.cells holds) :
    Belief d.entry holds := fun residual here =>
  (congrArg (SFinite.mass X) (d.entry_apply residual)).trans
    ((mass_bind_unit _ _).trans (cells residual here))

/-- **One belief read off another.** Its cells are the other's with some
forgotten, and its read at what is left is a function of the other's. -/
theorem entry_map {L' S' X' : Space.{0, 0} SFinite.realSource} (d : Drawn L S X)
    (d' : Drawn L' S' X') (forget : Hom L L') (after : Hom X X') (residual : S.Carrier)
    (residual' : S'.Carrier)
    (cells : d'.cells residual' =
      SFinite.bind (d.cells residual) (Hom.comp (SFinite.unit _) forget))
    (read : ∀ latent, d'.read (forget latent, residual') = after (d.read (latent, residual))) :
    d'.entry residual' = SFinite.map after (d.entry residual) := by
  rw [d'.entry_apply, cells, SFinite.bind_assoc]
  show _ = SFinite.bind (d.entry residual) (Hom.comp (SFinite.unit _) after)
  rw [d.bind_entry]
  refine SFinite.bind_congr rfl fun latent => ?_
  show SFinite.bind (SFinite.pure _ (forget latent)) _ =
    SFinite.pure _ (after (d.read (latent, residual)))
  rw [SFinite.pure_bind, ← read latent]
  rfl

/-- After code both sides run: the latents as before, the result shared. -/
noncomputable def pass (d : Drawn L (environment Δ) (environment Γ)) (A : Ty) :
    Drawn L (environment (A :: Δ)) (environment (A :: Γ)) where
  cells := Hom.comp d.cells (Space.second _ _)
  read := Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
    (Hom.comp d.read (Space.productMap (Hom.identity _) (Space.second _ _)))

/-- After a returned value: the latents as before, the value read off them. -/
noncomputable def alias (d : Drawn L (environment Δ) (environment Γ)) (B : Ty)
    (value : Hom (environment Γ) (space A)) :
    Drawn L (environment (B :: Δ)) (environment (A :: Γ)) where
  cells := Hom.comp d.cells (Space.second _ _)
  read := Hom.comp (Space.pair value (Hom.identity _))
    (Hom.comp d.read (Space.productMap (Hom.identity _) (Space.second _ _)))

/-- After a draw the residual does not run: one more latent, drawn from a
family at the residual's result and the latents before it. -/
noncomputable def delay (d : Drawn L (environment Δ) (environment Γ)) {stat : Ty}
    (family : Hom (Space.product (space stat) L) (SFinite.object (space A))) :
    Drawn (Space.product (space A) L) (environment (stat :: Δ)) (environment (A :: Γ)) where
  cells := SFinite.bindContext (Hom.comp d.cells (Space.second _ _)) (grown family)
  read := Space.pair (Hom.comp (Space.first _ _) (Space.first _ _))
    (Hom.comp d.read (Space.productMap (Space.second _ _) (Space.second _ _)))

theorem delay_cells (d : Drawn L (environment Δ) (environment Γ)) {stat : Ty}
    (family : Hom (Space.product (space stat) L) (SFinite.object (space A)))
    (point : (environment (stat :: Δ)).Carrier) :
    (d.delay family).cells point =
      SFinite.bind (d.cells point.2) (Space.curry (grown family) point) :=
  SFinite.bindContext_apply _ _ _

/-- After a score the latents absorbed: other cells at the residual's result,
the reads as before. -/
noncomputable def moved (d : Drawn L (environment Δ) (environment Γ)) {stat : Ty}
    (cells : Hom (environment (stat :: Δ)) (SFinite.object L)) :
    Drawn L (environment (stat :: Δ)) (environment (.unit :: Γ)) where
  cells := cells
  read := Space.pair (Hom.constant _ _ ())
    (Hom.comp d.read (Space.productMap (Hom.identity _) (Space.second _ _)))

/-- **Part of a belief realized.** The residual draws ahead a point that the
latents determine, and the latents keep their law given it: drawing the
latents and reading that point is drawing the point and then the latents. A
read of the new belief at the latents' own point is the old read, where the
latents have mass. -/
theorem realize {S' : Space.{0, 0} SFinite.realSource} (d : Drawn L S X) (d' : Drawn L S' X)
    (part : Hom (Space.product L S) S')
    (ahead : Hom S (SFinite.object S')) (residual : S.Carrier)
    (splits : SFinite.bind (d.cells residual)
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.comp part (Space.pair (Hom.identity _) (Hom.constant _ _ residual)))
            (Hom.identity _))) =
      SFinite.bind (ahead residual) (SFinite.bindContext d'.cells (SFinite.unit _)))
    (reads : SFinite.Concentrated (d.cells residual) fun latent =>
      d'.read (latent, part (latent, residual)) = d.read (latent, residual)) :
    d.entry residual = SFinite.bind (ahead residual) d'.entry := by
  calc d.entry residual
      = SFinite.bind (SFinite.bind (d.cells residual)
          (Hom.comp (SFinite.unit _)
            (Space.pair (Hom.comp part (Space.pair (Hom.identity _) (Hom.constant _ _ residual)))
              (Hom.identity _))))
          (Hom.comp (SFinite.unit X) (Hom.comp d'.read (Space.swap S' L))) := by
        rw [d.entry_apply, SFinite.bind_assoc]
        refine reads _ _ fun latent agrees => ?_
        show SFinite.pure _ (d.read (latent, residual)) =
          SFinite.bind (SFinite.pure (Space.product S' L) (part (latent, residual), latent)) _
        rw [SFinite.pure_bind, ← agrees]
        rfl
    _ = SFinite.bind (ahead residual) d'.entry := by
        rw [splits, SFinite.bind_assoc]
        refine SFinite.bind_congr rfl fun point => ?_
        show SFinite.bind (SFinite.bindContext d'.cells (SFinite.unit _) point) _ = d'.entry point
        rw [SFinite.bindContext_apply, SFinite.bind_assoc, d'.entry_apply]
        refine SFinite.bind_congr rfl fun latent => ?_
        show SFinite.bind (SFinite.pure (Space.product S' L) (point, latent)) _ = _
        rw [SFinite.pure_bind]
        rfl

end Drawn

section Rules

variable {L : Space.{0, 0} SFinite.realSource} {P : (environment Δ).Carrier → Prop}

/-- **Pass.** Code whose law reads no latent runs on the residual side
unchanged, and the latents wait. -/
theorem Marg.pass (d : Drawn L (environment Δ) (environment Γ)) {M : Code Γ g A} {R : Code Δ h A}
    (sourceSafe : Safe M Measure.Set.univ) (residualSafe : Safe R Measure.Set.univ)
    {Q : (environment (A :: Δ)).Carrier → Prop}
    (reads : ∀ residual, P residual → ∀ latent,
      law M sourceSafe (d.read (latent, residual)) = law R residualSafe residual)
    (keeps : ∀ residual, P residual →
      SFinite.Concentrated (law R residualSafe residual) fun result => Q (result, residual)) :
    Marg P d.entry M (Hom.identity _) R (d.pass A).entry Q := by
  refine ⟨sourceSafe, residualSafe, fun residual holds => ?_, keeps⟩
  let family : Hom (Space.product (space A) L) (SFinite.object (environment (A :: Γ))) :=
    Hom.comp (SFinite.unit _) (Space.pair (Space.first _ _)
      (Hom.comp (d.readAt residual) (Space.second _ _)))
  unfold Commutes
  rw [d.bind_entry]
  calc SFinite.bind (d.cells residual) (Hom.comp (kept M sourceSafe (Hom.identity _)) (d.readAt residual))
      = SFinite.bind (d.cells residual)
          (SFinite.bindContext (Hom.constant _ _ (law R residualSafe residual))
            (Hom.comp family (Space.swap L (space A)))) := by
        refine SFinite.bind_congr rfl fun latent => ?_
        rw [SFinite.bindContext_apply]
        show kept M sourceSafe (Hom.identity _) (d.read (latent, residual)) = _
        rw [kept_apply, reads residual holds latent]
        exact SFinite.bind_congr rfl fun _ => rfl
    _ = SFinite.bind (law R residualSafe residual)
          (SFinite.bindContext (Hom.constant _ _ (d.cells residual)) family) :=
        (SFinite.bind_comm _ _ _).symm
    _ = SFinite.bind (keepAll R residualSafe residual) (d.pass A).entry := by
        unfold keepAll
        rw [kept_apply, SFinite.bind_assoc]
        refine SFinite.bind_congr rfl fun result => ?_
        rw [SFinite.bindContext_apply]
        show _ = SFinite.bind (SFinite.pure _ (result, residual)) (d.pass A).entry
        rw [SFinite.pure_bind, Drawn.entry_apply]
        exact SFinite.bind_congr rfl fun _ => rfl

/-- **Alias.** A returned value is read off the latents; the residual returns
what it likes. -/
theorem Marg.alias (d : Drawn L (environment Δ) (environment Γ)) (value : Val Γ A)
    (valueSafe : Safe value Measure.Set.univ) (value' : Val Δ B)
    (value'Safe : Safe value' Measure.Set.univ) :
    Marg P d.entry (Phrase.ret value) (Hom.identity _) (Phrase.ret value')
      (d.alias B (Safe.Meaning.meaning value valueSafe)).entry
      (fun point => point.1 = Safe.Meaning.meaning value' value'Safe point.2 ∧ P point.2) :=
  Marg.of_ret (Safe.ret valueSafe) value' value'Safe (fun residual _ => by
      rw [d.bind_entry, Drawn.entry_apply]
      refine SFinite.bind_congr rfl fun latent => ?_
      exact (kept_ret value _ valueSafe (Hom.identity _) _).symm)
    fun _ holds => ⟨rfl, holds⟩

/-- **Defer.** A draw whose law, at the point the latents read, is a family at
a residual value and the latents: the residual returns that value and the
draw joins the latents. -/
theorem Marg.delay (d : Drawn L (environment Δ) (environment Γ)) {M : Code Γ g A}
    (sourceSafe : Safe M Measure.Set.univ) {stat : Ty} (place : Val Δ stat)
    (placeSafe : Safe place Measure.Set.univ)
    (family : Hom (Space.product (space stat) L) (SFinite.object (space A)))
    (draws : ∀ residual, P residual → ∀ latent,
      law M sourceSafe (d.read (latent, residual)) =
        family (Safe.Meaning.meaning place placeSafe residual, latent)) :
    Marg P d.entry M (Hom.identity _) (Phrase.ret place) (d.delay family).entry
      (fun point => point.1 = Safe.Meaning.meaning place placeSafe point.2 ∧ P point.2) :=
  Marg.of_ret sourceSafe place placeSafe (fun residual holds => by
      rw [d.bind_entry, Drawn.entry_apply, Drawn.delay_cells, SFinite.bind_assoc]
      refine SFinite.bind_congr rfl fun latent => ?_
      show SFinite.bind (grown family ((_, residual), latent)) _ =
        kept M sourceSafe (Hom.identity _) (d.read (latent, residual))
      rw [grown_apply, SFinite.bind_assoc, kept_apply, draws residual holds latent]
      refine SFinite.bind_congr rfl fun result => ?_
      exact SFinite.pure_bind _ _)
    fun _ holds => ⟨rfl, holds⟩

/-- **Close.** At a block's end the source keeps less and the belief after is
stated over less: its cells are the old ones with some forgotten, at a base
of the residual point, and it reads what the source keeps. -/
theorem Marg.close {K S' L' : Space.{0, 0} SFinite.realSource}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))} {M : Code Γ g A} {R : Code Δ h B}
    {d : Drawn L (environment (B :: Δ)) (environment (A :: Γ))}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (judgment : Marg P entry M (Hom.identity _) R d.entry Q) (keep : Hom (environment (A :: Γ)) K)
    (base : Hom (environment (B :: Δ)) S') (d' : Drawn L' S' K) (forget : Hom L L')
    (cells : ∀ point, Q point → d'.cells (base point) =
      SFinite.bind (d.cells point) (Hom.comp (SFinite.unit _) forget))
    (read : ∀ point, Q point → ∀ latent,
      d'.read (forget latent, base point) = keep (d.read (latent, point))) :
    Marg P entry M keep R (Hom.comp d'.entry base) Q :=
  (judgment.map keep).exit_congr fun point holds =>
    d.entry_map d' forget keep point (base point) (cells point holds) (read point holds)

/-- **Readback.** A derivation from nothing delayed: what the source keeps is
the residual, then the cells drawn, then the read. -/
theorem Marg.read {K : Space.{0, 0} SFinite.realSource} {M : Code Γ g A}
    {keep : Hom (environment (A :: Γ)) K} {R : Code Γ h B}
    {d : Drawn L (environment (B :: Γ)) K} {Q : (environment (B :: Γ)).Carrier → Prop}
    (judgment : Marg (fun _ => True) (Drawn.same (environment Γ)).entry M keep R d.entry Q)
    (input : (environment Γ).Carrier) :
    kept M judgment.sourceSafe keep input =
      SFinite.bind (keepAll R judgment.residualSafe input) d.entry := by
  have same : (Drawn.same (environment Γ)).entry = SFinite.unit (environment Γ) :=
    Hom.ext (Drawn.same_entry _)
  exact Marg.top (same ▸ judgment) input

end Rules

section Score

variable {L : Space.{0, 0} SFinite.realSource} {P : (environment Δ).Carrier → Prop}

/-- A point reweighted. -/
noncomputable def weighted {X : Space.{0, 0} SFinite.realSource} (weight : Hom X (space (.real .nonneg))) :
    Hom X (SFinite.object X) :=
  Hom.comp (SFinite.scale X) (Space.pair (Hom.comp finiteWeight weight) (SFinite.unit X))

theorem bind_weighted {X Y : Space.{0, 0} SFinite.realSource} (weight : Hom X (space (.real .nonneg)))
    (point : X.Carrier) (kernel : Hom X (SFinite.object Y)) :
    SFinite.bind (weighted weight point) kernel = SFinite.scale Y (finiteWeight (weight point), kernel point) := by
  show SFinite.bind (SFinite.scale X (finiteWeight (weight point), SFinite.pure X point)) kernel = _
  rw [← SFinite.scale_bind, SFinite.pure_bind]

/-- A score keeping its environment: the environment reweighted. -/
theorem kept_score (weight : Val Γ (.real .nonneg)) (safe : Safe (Phrase.score weight) Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ) (input : (environment Γ).Carrier) :
    kept (Phrase.score weight) safe (Hom.identity _) input =
      SFinite.scale _ (finiteWeight (Safe.Meaning.meaning weight weightSafe input),
        SFinite.pure (environment (.unit :: Γ)) ((), input)) := by
  rw [kept_apply, law_score weight safe weightSafe input, ← SFinite.scale_bind, SFinite.pure_bind]
  rfl

/-- A score then a return: the weight times the point mass at the value. -/
theorem law_scoreRet (weight : Val Δ (.real .nonneg)) (returned : Val Δ B)
    (weightSafe : Safe weight Measure.Set.univ) (returnedSafe : Safe returned Measure.Set.univ)
    (safe : Safe (Phrase.bind (Phrase.score weight) (Phrase.ret (returned.weaken .unit)))
      Measure.Set.univ) (input : (environment Δ).Carrier) :
    law (Phrase.bind (Phrase.score weight) (Phrase.ret (returned.weaken .unit))) safe input =
      SFinite.scale (space B) (finiteWeight (Safe.Meaning.meaning weight weightSafe input),
        SFinite.pure (space B) (Safe.Meaning.meaning returned returnedSafe input)) := by
  have weakened : Safe (returned.weaken .unit) Measure.Set.univ := Safe.rename _ _ returnedSafe
  rw [law_bind _ _ safe (Safe.score weightSafe) (Safe.ret weakened) input,
    law_score weight _ weightSafe input, ← SFinite.scale_bind, SFinite.pure_bind]
  show SFinite.scale _ (_, law (Phrase.ret (returned.weaken .unit)) _ ((), input)) = _
  rw [law_ret _ _ weakened, Safe.Meaning.weaken returned returnedSafe weakened]
  rfl

/-- **A score against a weight and a value.** The residual scores a weight
and returns a value; the belief after, at that value and scaled by that
weight, is the belief before reweighted by the source's score. What holds
after is owed only where the weight is not zero. -/
theorem Marg.of_score {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    (weight : Val Γ (.real .nonneg)) (weightSafe : Safe weight Measure.Set.univ)
    (weight' : Val Δ (.real .nonneg)) (weight'Safe : Safe weight' Measure.Set.univ)
    (value' : Val Δ B) (value'Safe : Safe value' Measure.Set.univ)
    {exit : Hom (environment (B :: Δ)) (SFinite.object (environment (.unit :: Γ)))}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    (exitAt : ∀ residual, P residual →
      SFinite.scale _ (finiteWeight (Safe.Meaning.meaning weight' weight'Safe residual),
          exit (Safe.Meaning.meaning value' value'Safe residual, residual)) =
        SFinite.bind (entry residual)
          (kept (Phrase.score weight) (Safe.score weightSafe) (Hom.identity _)))
    (keepsAt : ∀ residual, P residual →
      finiteWeight (Safe.Meaning.meaning weight' weight'Safe residual) ≠ Real.ENNReal.zero →
      Q (Safe.Meaning.meaning value' value'Safe residual, residual)) :
    Marg P entry (Phrase.score weight) (Hom.identity _)
      (Phrase.bind (Phrase.score weight') (Phrase.ret (value'.weaken .unit))) exit Q := by
  have residualSafe : Safe (Phrase.bind (Phrase.score weight') (Phrase.ret (value'.weaken .unit)))
      Measure.Set.univ := Safe.bind (Safe.score weight'Safe) (Safe.ret (Safe.rename _ _ value'Safe))
  refine ⟨Safe.score weightSafe, residualSafe, fun residual holds => ?_, fun residual holds => ?_⟩
  · unfold Commutes keepAll
    rw [← exitAt residual holds, kept_apply,
      law_scoreRet weight' value' weight'Safe value'Safe residualSafe residual, SFinite.bind_assoc,
      ← SFinite.scale_bind, SFinite.pure_bind]
    show _ = SFinite.scale _ (_, SFinite.bind (SFinite.pure _ _) exit)
    rw [SFinite.pure_bind]
    rfl
  · rw [law_scoreRet weight' value' weight'Safe value'Safe residualSafe residual]
    by_cases none : finiteWeight (Safe.Meaning.meaning weight' weight'Safe residual) = Real.ENNReal.zero
    · rw [none, SFinite.scale_zero]
      exact fun first second _ => (SFinite.zero_bind first).trans (SFinite.zero_bind second).symm
    · exact SFinite.concentrated_scale _ (SFinite.concentrated_pure _ (keepsAt residual holds none))

/-- **Absorb.** A score the latents absorb: reweighted by it, their law is a
weight times another law at a value. The entry through the score is then that
weight times the entry of the other law at the value. -/
theorem Drawn.score_entry (d : Drawn L (environment Δ) (environment Γ))
    (weight : Val Γ (.real .nonneg)) (weightSafe : Safe weight Measure.Set.univ) {stat : Ty}
    (cells : Hom (environment (stat :: Δ)) (SFinite.object L)) (factor : Real.ENNReal)
    (moved : (space stat).Carrier) (residual : (environment Δ).Carrier)
    (conjugate : SFinite.bind (d.cells residual)
        (weighted (Hom.comp (Safe.Meaning.meaning weight weightSafe) (d.readAt residual))) =
      SFinite.scale _ (factor, cells (moved, residual))) :
    SFinite.bind (d.entry residual)
        (kept (Phrase.score weight) (Safe.score weightSafe) (Hom.identity _)) =
      SFinite.scale _ (factor, (d.moved cells).entry (moved, residual)) := by
  symm
  rw [d.bind_entry, Drawn.entry_apply, SFinite.scale_bind]
  show SFinite.bind (SFinite.scale L (_, cells _)) _ = _
  rw [← conjugate, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun latent => ?_
  show SFinite.bind (weighted _ latent) _ =
    kept (Phrase.score weight) _ (Hom.identity _) (d.read (latent, residual))
  rw [bind_weighted, kept_score weight _ weightSafe]
  rfl

/-- A family's conjugacy beneath what is drawn after it: a likelihood the
family absorbs is absorbed by the family followed by anything. -/
theorem absorb_under {V Y : Space.{0, 0} SFinite.realSource} {prior posterior : SFinite.Law V}
    {likelihood : Hom V (space (.real .nonneg))} {evidence : Probability.Real.ENNReal}
    (conjugate : SFinite.bind prior (weighted likelihood) = SFinite.scale V (evidence, posterior))
    (rest : Hom V (SFinite.object Y)) :
    SFinite.bind prior (Hom.comp (SFinite.scale Y) (Space.pair (Hom.comp finiteWeight likelihood) rest)) =
      SFinite.scale Y (evidence, SFinite.bind posterior rest) := by
  rw [SFinite.scale_bind, ← conjugate, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun value => (bind_weighted likelihood value rest).symm

end Score

section Closed

variable {L : Space.{0, 0} SFinite.realSource} {E S S' C C' : Ty}
  {P : (environment Δ).Carrier → Prop}

/-- A passed belief at a value is the belief with the value beside it. -/
theorem Drawn.pass_entry (d : Drawn L (environment Δ) (environment Γ)) (value : (space A).Carrier)
    (residual : (environment Δ).Carrier) :
    (d.pass A).entry (value, residual) = SFinite.bind (d.entry residual) (beside value) := by
  rw [Drawn.entry_apply, d.bind_entry]
  exact SFinite.bind_congr rfl fun _ => rfl

/-- A reading no latent changes is shared with the residual's. -/
theorem Drawn.shares {X V Z : Space.{0, 0} SFinite.realSource} (d : Drawn L Z X)
    {holds : Z.Carrier → Prop} (source : Hom X V) (residual : Hom Z V)
    (reads : ∀ point, holds point → ∀ latent, source (d.read (latent, point)) = residual point) :
    Shares holds d.entry source residual := fun point here => by
  rw [d.entry_apply]
  exact concentrated_map (concentrated_of_forall fun _ => trivial)
    fun latent _ => reads point here latent

/-- **Loop.** One belief over the residual's state is the invariant. The step
starts from it with the row beside it, and ends at it with the row and the old
state dropped. -/
theorem Marg.loop {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S} {ys : Val Γ (.list E)}
    {initial' : Code Δ h S'} {step' : Code (E :: S' :: Δ) h S'} {ys' : Val Δ (.list E)}
    {d : Drawn L (environment (S' :: Δ)) (environment (S :: Γ))}
    {invariant : (environment (S' :: Δ)).Carrier → Prop}
    {stepKeeps : (environment (S' :: E :: S' :: Δ)).Carrier → Prop}
    (ysSafe : Safe ys Measure.Set.univ) (ysSafe' : Safe ys' Measure.Set.univ)
    (start : Marg P entry initial (Hom.identity _) initial' d.entry invariant)
    (each : Marg (fun (point : (environment (E :: S' :: Δ)).Carrier) => invariant point.2)
      (d.pass E).entry step dropRow step' (Hom.comp d.entry dropRow) stepKeeps)
    (reads : Shares P entry (Safe.Meaning.meaning ys ysSafe) (Safe.Meaning.meaning ys' ysSafe'))
    (keepsAt : ∀ point, stepKeeps point → invariant (dropRow point)) :
    Marg P entry (Code.foldM initial step ys) (Hom.identity _) (Code.foldM initial' step' ys') d.entry
      invariant :=
  Marg.foldM_every ysSafe ysSafe' start each reads (fun row point _ => d.pass_entry row point)
    (fun _ _ => rfl) keepsAt

/-- **Branch.** Each arm starts from the belief with its value beside it, and
both end at one belief with that value dropped. -/
theorem Marg.branch {K : Space.{0, 0} SFinite.realSource}
    (d : Drawn L (environment Δ) (environment Γ))
    {v : Val Γ (.sum C C')} {w : Val Δ (.sum C C')}
    {M₁ : Code (C :: Γ) g A} {M₂ : Code (C' :: Γ) g A}
    {R₁ : Code (C :: Δ) h B} {R₂ : Code (C' :: Δ) h B}
    {keep : Hom (environment (A :: Γ)) K} {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    {Q₁ : (environment (B :: C :: Δ)).Carrier → Prop}
    {Q₂ : (environment (B :: C' :: Δ)).Carrier → Prop}
    (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ)
    (first : Marg (fun (point : (environment (C :: Δ)).Carrier) =>
        P point.2 ∧ Safe.Meaning.meaning w wSafe point.2 = Sum.inl point.1)
      (d.pass C).entry M₁ (Hom.comp keep dropMiddle) R₁ (Hom.comp exit dropMiddle) Q₁)
    (second : Marg (fun (point : (environment (C' :: Δ)).Carrier) =>
        P point.2 ∧ Safe.Meaning.meaning w wSafe point.2 = Sum.inr point.1)
      (d.pass C').entry M₂ (Hom.comp keep dropMiddle) R₂ (Hom.comp exit dropMiddle) Q₂)
    (reads : Shares P d.entry (Safe.Meaning.meaning v vSafe) (Safe.Meaning.meaning w wSafe))
    (firstKeeps : ∀ point, Q₁ point → Q (dropMiddle point))
    (secondKeeps : ∀ point, Q₂ point → Q (dropMiddle point)) :
    Marg P d.entry (Phrase.sumCases v M₁ M₂) keep (Phrase.sumCases w R₁ R₂) exit Q :=
  Marg.cases vSafe wSafe first second reads
    (fun value residual _ _ => d.pass_entry value residual)
    (fun value residual _ _ => d.pass_entry value residual)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) firstKeeps secondKeeps

end Closed

section Realize

variable {V : Ty} {h₀ : Grade} {K L : Space.{0, 0} SFinite.realSource}

/-- **Force, of a part.** The residual draws a value the latents determine and
goes on from the latents' law given it. Whatever is not drawn stays delayed. -/
theorem Marg.realize {P : (environment Δ).Carrier → Prop}
    (d : Drawn L (environment Δ) (environment Γ))
    (d' : Drawn L (environment (V :: Δ)) (environment Γ))
    {M : Code Γ g A} {keep : Hom (environment (A :: Γ)) K}
    {R₀ : Code Δ h₀ V} {R : Code (V :: Δ) h B}
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {P' : (environment (V :: Δ)).Carrier → Prop}
    {Q' : (environment (B :: V :: Δ)).Carrier → Prop} {Q : (environment (B :: Δ)).Carrier → Prop}
    (prefixSafe : Safe R₀ Measure.Set.univ)
    (rest : Marg P' d'.entry M keep R (Hom.comp exit dropMiddle) Q')
    (part : Hom (Space.product L (environment Δ)) (space V))
    (splits : ∀ residual, P residual →
      SFinite.bind (d.cells residual)
        (Hom.comp (SFinite.unit _)
          (Space.pair
            (Hom.comp (Space.pair part (Space.second _ _))
              (Space.pair (Hom.identity _) (Hom.constant _ _ residual)))
            (Hom.identity _))) =
      SFinite.bind (keepAll R₀ prefixSafe residual) (SFinite.bindContext d'.cells (SFinite.unit _)))
    (reads : ∀ residual, P residual → SFinite.Concentrated (d.cells residual) fun latent =>
      d'.read (latent, (part (latent, residual), residual)) = d.read (latent, residual))
    (holds : ∀ residual, P residual →
      SFinite.Concentrated (law R₀ prefixSafe residual) fun value => P' (value, residual))
    (keepsAt : ∀ point, Q' point → Q (dropMiddle point)) :
    Marg P d.entry M keep (Phrase.bind R₀ R) exit Q :=
  Marg.force prefixSafe rest
    (fun residual here =>
      d.realize d' (Space.pair part (Space.second _ _)) (keepAll R₀ prefixSafe) residual
        (splits residual here) (reads residual here))
    holds keepsAt

end Realize

end RePPL.Inference.Marginal
