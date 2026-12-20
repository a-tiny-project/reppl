module

public import RePPL.Ch.Meaning.Square
public import RePPL.Ch.Meaning.FirstOrder.Fold
public import RePPL.Ch.Meaning.Retry.Kernel
public import Probability.Measure.Kernel.FoldList

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Cell

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square

variable {T X : Space.{0, 0} SFinite.realSource}

noncomputable def cell (draw : Hom T (SFinite.object X)) :
    Hom (Space.sum T X) (SFinite.object X) :=
  Space.copair draw (SFinite.unit X)

noncomputable def scoreSource (likelihood : Hom X SFinite.weightSpace) :
    Hom X (SFinite.object X) :=
  Hom.comp (SFinite.weightedPoint X) (Space.pair likelihood (Hom.identity X))

noncomputable def updateTarget (likelihood : Hom X SFinite.weightSpace)
    (evidence : Hom T SFinite.weightSpace) (move : Hom T T) :
    Hom (Space.sum T X) (SFinite.object (Space.sum T X)) :=
  Hom.comp (SFinite.weightedPoint _)
    (Space.pair (Space.copair evidence likelihood)
      (Space.copair (Hom.comp (Space.inl T X) move) (Space.inr T X)))

noncomputable def copySource : Hom X (SFinite.object (Space.product X X)) :=
  Hom.comp (SFinite.unit _) (Space.pair (Hom.identity X) (Hom.identity X))

noncomputable def forceTarget (draw : Hom T (SFinite.object X)) :
    Hom (Space.sum T X) (SFinite.object (Space.product X (Space.sum T X))) :=
  SFinite.bindContext (cell draw)
    (Hom.comp (SFinite.unit _)
      (Space.pair (Space.second _ _) (Hom.comp (Space.inr T X) (Space.second _ _))))

noncomputable def forceExit (draw : Hom T (SFinite.object X)) :
    Hom (Space.product X (Space.sum T X)) (SFinite.object (Space.product X X)) :=
  SFinite.bindContext (Hom.comp (cell draw) (Space.second _ _))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))

theorem sum_cases {motive : (Space.sum T X).Carrier → Prop}
    (left : ∀ statistic, motive (Space.inl T X statistic))
    (right : ∀ latent, motive (Space.inr T X latent)) (c : (Space.sum T X).Carrier) : motive c := by
  cases c with
  | inl statistic => exact left statistic
  | inr latent => exact right latent

theorem cell_inr (draw : Hom T (SFinite.object X)) (latent : X.Carrier) :
    cell draw (Space.inr T X latent) = SFinite.pure X latent :=
  rfl

theorem updateTarget_inl (likelihood : Hom X SFinite.weightSpace)
    (evidence : Hom T SFinite.weightSpace) (move : Hom T T) (statistic : T.Carrier) :
    updateTarget likelihood evidence move (Space.inl T X statistic) =
      SFinite.scale _ (evidence statistic, SFinite.pure _ (Space.inl T X (move statistic))) :=
  rfl

theorem updateTarget_inr (likelihood : Hom X SFinite.weightSpace)
    (evidence : Hom T SFinite.weightSpace) (move : Hom T T) (latent : X.Carrier) :
    updateTarget likelihood evidence move (Space.inr T X latent) =
      SFinite.scale _ (likelihood latent, SFinite.pure _ (Space.inr T X latent)) :=
  rfl

theorem forceTarget_apply (draw : Hom T (SFinite.object X)) (c : (Space.sum T X).Carrier) :
    forceTarget draw c =
      SFinite.bind (cell draw c)
        (Hom.comp (SFinite.unit (Space.product X (Space.sum T X)))
          (Space.pair (Hom.identity X) (Space.inr T X))) :=
  SFinite.bindContext_apply _ _ _

theorem forceExit_apply (draw : Hom T (SFinite.object X)) (latent : X.Carrier)
    (c : (Space.sum T X).Carrier) :
    forceExit draw (latent, c) =
      SFinite.bind (cell draw c)
        (Hom.comp (SFinite.unit (Space.product X X))
          (Space.pair (Hom.constant X X latent) (Hom.identity X))) :=
  SFinite.bindContext_apply _ _ _

theorem update_commutes (draw : Hom T (SFinite.object X))
    (likelihood : Hom X SFinite.weightSpace) (evidence : Hom T SFinite.weightSpace)
    (move : Hom T T)
    (scores : ∀ statistic, SFinite.weight likelihood (draw statistic) =
      SFinite.scale X (evidence statistic, draw (move statistic)))
    (c : (Space.sum T X).Carrier) :
    Commutes (cell draw) (scoreSource likelihood) (updateTarget likelihood evidence move)
      (cell draw) c := by
  unfold Commutes
  induction c using sum_cases with
  | left statistic =>
      rw [updateTarget_inl, ← SFinite.scale_bind, SFinite.pure_bind]
      exact scores statistic
  | right latent =>
      rw [updateTarget_inr, ← SFinite.scale_bind, SFinite.pure_bind, cell_inr, SFinite.pure_bind]
      rfl

theorem force_commutes (draw : Hom T (SFinite.object X)) (c : (Space.sum T X).Carrier) :
    Commutes (cell draw) copySource (forceTarget draw) (forceExit draw) c := by
  unfold Commutes
  rw [forceTarget_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun latent => ?_
  show copySource latent = SFinite.bind (SFinite.pure (Space.product X (Space.sum T X))
    (latent, Space.inr T X latent)) (forceExit draw)
  rw [SFinite.pure_bind, forceExit_apply, cell_inr, SFinite.pure_bind]
  rfl

end RePPL.Inference.Marginal.Cell
