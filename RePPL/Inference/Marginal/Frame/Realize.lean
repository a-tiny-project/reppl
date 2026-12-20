module

public import RePPL.Inference.Marginal.Frame.Extend

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Realize

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame (two)
open RePPL.Inference.Marginal.Frame.Extend (Chain)

variable {Γ Δ : Ctx} {A V T U θ stat : Ty} {g h : Grade} {K : Space.{0, 0} SFinite.realSource}
  {F : DrawFamily stat V}

section Realize

variable (chain : Chain F θ A) {place : Val Δ stat} {parameter : Val Δ θ}
  (placeSafe : Safe place Measure.Set.univ) (parameterSafe : Safe parameter Measure.Set.univ)

theorem extendSafe (chain : Chain F θ A) {place : Val Δ stat} {parameter : Val Δ θ}
    (placeSafe : Safe place Measure.Set.univ) (parameterSafe : Safe parameter Measure.Set.univ) :
    Safe (chain.extend.subst (two place parameter)) Measure.Set.univ :=
  Safe.subst _ _ (fun | .head => placeSafe | .tail .head => parameterSafe) chain.extendSafe

theorem extend_meaning (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (chain.extend.subst (two place parameter))
        (extendSafe chain placeSafe parameterSafe) residual =
      chain.extendAt (Safe.Meaning.meaning place placeSafe residual)
        (Safe.Meaning.meaning parameter parameterSafe residual) :=
  Safe.Meaning.subst_at chain.extend chain.extendSafe (two place parameter)
    (fun | .head => placeSafe | .tail .head => parameterSafe) _ residual _
    fun | .head => rfl | .tail .head => rfl

def predict (chain : Chain F θ A) (place : Val Δ stat) (parameter : Val Δ θ) : Code Δ .prob A :=
  chain.root.draw.subst fun | .head => .projectFirst (chain.extend.subst (two place parameter))

theorem predictSafe (chain : Chain F θ A) {place : Val Δ stat} {parameter : Val Δ θ}
    (placeSafe : Safe place Measure.Set.univ) (parameterSafe : Safe parameter Measure.Set.univ) :
    Safe (predict chain place parameter) Measure.Set.univ :=
  chain.root.call_safe _ (Safe.projectFirst (extendSafe chain placeSafe parameterSafe))

theorem predict_law (safe : Safe (predict chain place parameter) Measure.Set.univ)
    (residual : (environment Δ).Carrier) :
    law (predict chain place parameter) safe residual =
      chain.root.drawLaw (chain.extendAt (Safe.Meaning.meaning place placeSafe residual)
        (Safe.Meaning.meaning parameter parameterSafe residual)).1 :=
  (chain.root.law_call _ (fun | .head => Safe.projectFirst (extendSafe chain placeSafe parameterSafe))
    safe residual).trans
    (congrArg chain.root.drawLaw
      ((Safe.Rules.projectFirst_apply _ _ (extendSafe chain placeSafe parameterSafe) residual).trans
        (congrArg Prod.fst (extend_meaning chain placeSafe parameterSafe residual))))

noncomputable def childAt : Hom (Space.product (environment Δ) (space V)) (SFinite.object (space A)) :=
  Hom.comp (law chain.kernel chain.kernelSafe)
    (Space.pair (Space.second _ _)
      (Space.pair (Hom.comp (Safe.Meaning.meaning parameter parameterSafe) (Space.first _ _))
        (Hom.constant _ (environment []) ())))

noncomputable def jointCells : Hom (environment Δ) (SFinite.object (Space.product (space A) (space V))) :=
  SFinite.bindContext (Hom.comp F.drawLaw (Safe.Meaning.meaning place placeSafe))
    (SFinite.bindContext (childAt chain parameterSafe)
      (Hom.comp (SFinite.unit _)
        (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))

noncomputable def givenCells :
    Hom (environment (A :: Δ)) (SFinite.object (Space.product (space A) (space V))) :=
  SFinite.bindContext
    (Hom.comp chain.cond.drawLaw
      (Space.pair
        (Hom.comp (Safe.Meaning.meaning (Phrase.projectSecond (chain.extend.subst (two place parameter)))
          (Safe.projectSecond (extendSafe chain placeSafe parameterSafe))) (Space.second _ _))
        (Space.first _ _)))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Space.first _ _)) (Space.second _ _)))

variable (read : Hom (Space.product (Space.product (space A) (space V)) (environment Δ)) (environment Γ))

noncomputable def before : Drawn (Space.product (space A) (space V)) (environment Δ) (environment Γ) where
  cells := jointCells chain placeSafe parameterSafe
  read := read

noncomputable def after :
    Drawn (Space.product (space A) (space V)) (environment (A :: Δ)) (environment Γ) where
  cells := givenCells chain placeSafe parameterSafe
  read := Hom.comp read
    (Space.pair
      (Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
        (Hom.comp (Space.second _ _) (Space.first _ _)))
      (Hom.comp (Space.second _ _) (Space.second _ _)))

noncomputable def realized :
    Hom (Space.product (Space.product (space A) (space V)) (environment Δ)) (space A) :=
  Hom.comp (Space.first _ _) (Space.first _ _)

theorem splits (flips : chain.Flips) (residual : (environment Δ).Carrier) :
    SFinite.bind (jointCells chain placeSafe parameterSafe residual)
        (Hom.comp (SFinite.unit _)
          (Space.pair
            (Hom.comp (Space.pair realized (Space.second _ _))
              (Space.pair (Hom.identity _) (Hom.constant _ _ residual)))
            (Hom.identity _))) =
      SFinite.bind (keepAll (predict chain place parameter) (predictSafe chain placeSafe parameterSafe) residual)
        (SFinite.bindContext (givenCells chain placeSafe parameterSafe) (SFinite.unit _)) := by
  let joint : Hom (Space.product (space A) (space V))
      (SFinite.object (Space.product (environment (A :: Δ)) (Space.product (space A) (space V)))) :=
    Hom.comp (SFinite.unit _)
      (Space.pair (Space.pair (Space.first _ _) (Hom.constant _ (environment Δ) residual)) (Hom.identity _))
  refine Eq.trans ?_ ((RePPL.Ch.Meaning.Square.Flips.read (flips (Safe.Meaning.meaning place placeSafe residual)
    (Safe.Meaning.meaning parameter parameterSafe residual)) joint).trans ?_)
  · rw [jointCells, SFinite.bindContext_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun parent => ?_
    show SFinite.bind (SFinite.bindContext (childAt chain parameterSafe) _ (residual, parent)) _ = _
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun child => ?_
    show SFinite.bind (SFinite.pure (Space.product (space A) (space V)) (child, parent)) _ = _
    rw [SFinite.pure_bind]
    rfl
  · rw [kept_apply, predict_law chain placeSafe parameterSafe, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun child => ?_
    show _ = SFinite.bind (SFinite.pure (environment (A :: Δ)) (child, residual)) _
    rw [SFinite.pure_bind, SFinite.bindContext_apply, SFinite.bindContext_apply, givenCells,
      SFinite.bindContext_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr ?_ fun parent => ?_
    · exact congrArg (fun statistic => chain.cond.drawLaw (statistic, child))
        ((Safe.Rules.projectSecond_apply _ _ (extendSafe chain placeSafe parameterSafe) residual).trans
          (congrArg Prod.snd (extend_meaning chain placeSafe parameterSafe residual))).symm
    · show _ = SFinite.bind (SFinite.pure (Space.product (space A) (space V)) (child, parent)) _
      rw [SFinite.pure_bind]
      rfl

theorem realize (flips : chain.Flips) {P : (environment Δ).Carrier → Prop}
    {M : Code Γ g T} {keep : Hom (environment (T :: Γ)) K} {R : Code (A :: Δ) h U}
    {exit : Hom (environment (U :: Δ)) (SFinite.object K)}
    {P' : (environment (A :: Δ)).Carrier → Prop} {Q' : (environment (U :: A :: Δ)).Carrier → Prop}
    {Q : (environment (U :: Δ)).Carrier → Prop}
    (rest : Marg P' (after chain placeSafe parameterSafe read).entry M keep R (Hom.comp exit dropMiddle) Q')
    (holds : ∀ residual, P residual →
      SFinite.Concentrated (law (predict chain place parameter) (predictSafe chain placeSafe parameterSafe)
        residual) fun value => P' (value, residual))
    (keepsAt : ∀ point, Q' point → Q (dropMiddle point)) :
    Marg P (before chain placeSafe parameterSafe read).entry M keep
      (Phrase.bind (predict chain place parameter) R) exit Q :=
  Marg.realize (before chain placeSafe parameterSafe read) (after chain placeSafe parameterSafe read)
    (predictSafe chain placeSafe parameterSafe) rest realized
    (fun residual _ => splits chain placeSafe parameterSafe flips residual)
    (fun _ _ => RePPL.Inference.Marginal.concentrated_of_forall fun _ => rfl) holds keepsAt

end Realize

end RePPL.Inference.Marginal.Frame.Realize
