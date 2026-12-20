module

public import RePPL.Inference.Marginal.Frame
public import RePPL.Inference.Marginal.Frame.Pack
public import RePPL.Ch.Meaning.Square.Flip

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Extend

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Pack (under under_safe meaning_under)

variable {Γ Δ L : Ctx} {A K V W θ stat param : Ty} {g : Grade}

structure Chain (F : DrawFamily stat V) (θ A : Ty) where
  rootStat : Ty
  condStat : Ty
  root : DrawFamily rootStat A
  cond : DrawFamily (.product condStat A) V
  kernel : Code [V, θ] .prob A
  extend : Val [stat, θ] (.product rootStat condStat)
  kernelSafe : Safe kernel Measure.Set.univ
  extendSafe : Safe extend Measure.Set.univ

namespace Chain

variable {F : DrawFamily stat V} (chain : Chain F θ A)

noncomputable def kernelAt (parameter : (space θ).Carrier) : Hom (space V) (SFinite.object (space A)) :=
  Hom.comp (law chain.kernel chain.kernelSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment [θ]) (parameter, ())))

theorem kernelAt_apply (parameter : (space θ).Carrier) (value : (space V).Carrier) :
    chain.kernelAt parameter value = law chain.kernel chain.kernelSafe (value, parameter, ()) :=
  Hom.comp_apply _ _ _

noncomputable def condAt (statistic : (space chain.condStat).Carrier) :
    Hom (space A) (SFinite.object (space V)) :=
  Hom.comp chain.cond.drawLaw (Space.pair (Hom.constant _ _ statistic) (Hom.identity _))

noncomputable def extendAt (statistic : (space stat).Carrier) (parameter : (space θ).Carrier) :
    (space (.product chain.rootStat chain.condStat)).Carrier :=
  Safe.Meaning.meaning chain.extend chain.extendSafe (statistic, parameter, ())

def behind (statistic : Val (param :: L) stat) :
    Val (.product param θ :: L) (.product chain.rootStat chain.condStat) :=
  chain.extend.subst
    (two (statistic.subst (under (.projectFirst (.var .head)))) (.projectSecond (.var .head)))

theorem behind_images {statistic : Val (param :: L) stat}
    (statisticSafe : Safe statistic Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [stat, θ] ty),
      Safe (two (statistic.subst (under (.projectFirst (.var (Var.head (context := L))))))
        (.projectSecond (.var (Var.head (context := L) (ty := .product param θ)))) boundVar)
        Measure.Set.univ := fun
  | .head => Safe.subst _ _ (under_safe (Safe.projectFirst (Safe.var _))) statisticSafe
  | .tail .head => Safe.projectSecond (Safe.var _)

theorem behind_safe {statistic : Val (param :: L) stat}
    (statisticSafe : Safe statistic Measure.Set.univ) :
    Safe (chain.behind (θ := θ) statistic) Measure.Set.univ :=
  Safe.subst _ _ (behind_images statisticSafe) chain.extendSafe

theorem meaning_behind (statistic : Val (param :: L) stat)
    (statisticSafe : Safe statistic Measure.Set.univ)
    (safe : Safe (chain.behind (θ := θ) statistic) Measure.Set.univ)
    (place : (space param).Carrier) (parameter : (space θ).Carrier)
    (latent : (environment L).Carrier) :
    Safe.Meaning.meaning (chain.behind statistic) safe ((place, parameter), latent) =
      chain.extendAt (Safe.Meaning.meaning statistic statisticSafe (place, latent)) parameter :=
  Safe.Meaning.subst_at chain.extend chain.extendSafe _ (behind_images statisticSafe) safe _
    (Safe.Meaning.meaning statistic statisticSafe (place, latent), (parameter, ())) fun
    | .head => by
        refine (meaning_under (Q := .product param θ) statistic statisticSafe
          (.projectFirst (.var .head)) (Safe.projectFirst (Safe.var _)) _ (place, parameter)
          latent).trans ?_
        show Safe.Meaning.meaning statistic statisticSafe (_, latent) =
          Safe.Meaning.meaning statistic statisticSafe (place, latent)
        refine congrArg (fun head => Safe.Meaning.meaning statistic statisticSafe (head, latent)) ?_
        refine (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans ?_
        exact congrArg Prod.fst
          (Safe.Values.var_apply (Var.head (context := L) (ty := .product param θ)) (Safe.var _)
            ((place, parameter), latent))
    | .tail .head => by
        refine (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans ?_
        exact congrArg Prod.snd
          (Safe.Values.var_apply (Var.head (context := L) (ty := .product param θ)) (Safe.var _)
            ((place, parameter), latent))

def Flips : Prop :=
  ∀ statistic parameter,
    RePPL.Ch.Meaning.Square.Flips (F.drawLaw statistic) (chain.kernelAt parameter)
      (chain.root.drawLaw (chain.extendAt statistic parameter).1)
      (chain.condAt (chain.extendAt statistic parameter).2)

theorem kernelAt_probability (parameter : (space θ).Carrier) (value : (space V).Carrier) :
    Measure.Measure.IsProbability (chain.kernelAt parameter value).val := by
  rw [kernelAt_apply]
  exact SFinite.ofProbability_probability _

theorem condAt_probability (statistic : (space chain.condStat).Carrier) (value : (space A).Carrier) :
    Measure.Measure.IsProbability (chain.condAt statistic value).val :=
  SFinite.ofProbability_probability _

end Chain

theorem _root_.RePPL.Inference.Marginal.DrawFamily.drawLaw_probability (D : DrawFamily stat V) (statistic : (space stat).Carrier) :
    Measure.Measure.IsProbability (D.drawLaw statistic).val :=
  SFinite.ofProbability_probability _

theorem joint_mass {P C K : Space.{0, 0} SFinite.realSource} (prior : SFinite.Law P)
    (kernel : Hom P (SFinite.object C)) (next : Hom (Space.product P C) (SFinite.object K))
    (normalized : Measure.Measure.IsProbability prior.val)
    (fibers : ∀ parent, Measure.Measure.IsProbability (kernel parent).val)
    (nexts : ∀ pair, Measure.Measure.IsProbability (next pair).val) :
    SFinite.mass K (SFinite.bind prior (SFinite.bindContext kernel next)) = Real.ENNReal.one :=
  (SFinite.bind_probability prior _ normalized fun parent => by
    rw [SFinite.bindContext_apply]
    exact SFinite.bind_probability _ _ (fibers parent) fun child => nexts (parent, child)).univ_eq_one

theorem Chain.flips_of_absorbs {obs : Ty} (F : CellFamily stat V obs)
    (chain : Chain F.toDrawFamily θ A) (absorbs : F.Absorbs)
    (statistic : (space stat).Carrier) (parameter : (space θ).Carrier)
    (base : SFinite.Law (space A)) (row : Hom (space A) (space obs)) (factor : Real.ENNReal)
    (kernelReads : chain.kernelAt parameter =
      observeBy base (Hom.comp F.likelihoodJoint
        (Space.pair (Space.first _ _) (Hom.comp row (Space.second _ _)))))
    (rootReads : SFinite.weight (Hom.comp (F.evidenceAt statistic) row) base =
      SFinite.scale _ (factor, chain.root.drawLaw (chain.extendAt statistic parameter).1))
    (condReads : chain.condAt (chain.extendAt statistic parameter).2 =
      Hom.comp (F.posteriorAt statistic) row) :
    RePPL.Ch.Meaning.Square.Flips (F.drawLaw statistic) (chain.kernelAt parameter)
      (chain.root.drawLaw (chain.extendAt statistic parameter).1)
      (chain.condAt (chain.extendAt statistic parameter).2) := by
  have left := joint_mass (F.drawLaw statistic) (chain.kernelAt parameter)
    (Hom.comp (SFinite.unit _) (Space.swap _ _)) (F.toDrawFamily.drawLaw_probability statistic)
    (chain.kernelAt_probability parameter) (fun _ => SFinite.pure_probability _ _)
  have right := joint_mass (chain.root.drawLaw (chain.extendAt statistic parameter).1)
    (chain.condAt (chain.extendAt statistic parameter).2) (SFinite.unit _)
    (chain.root.drawLaw_probability _) (chain.condAt_probability _)
    (fun _ => SFinite.pure_probability _ _)
  have joint := draw_of_scores (F.drawLaw statistic) base
    (Hom.comp F.likelihoodJoint (Space.pair (Space.first _ _) (Hom.comp row (Space.second _ _))))
    (Hom.comp (F.evidenceAt statistic) row) (Hom.comp (F.posteriorAt statistic) row)
    fun child => absorbs statistic (row child)
  rw [← kernelReads, rootReads, ← condReads, ← SFinite.scale_bind] at joint
  have one : factor = Real.ENNReal.one := by
    have masses := congrArg (SFinite.mass _) joint
    rw [SFinite.mass_scale, left, right, Real.ENNReal.mul_one] at masses
    exact masses.symm
  rw [one, SFinite.scale_one] at joint
  exact joint

theorem drawn_cells {Δ Γ : Ctx} (b : Frame Δ Γ) (safe : b.Defined) :
    (b.drawn safe).cells = b.cells.law safe.cells := rfl

theorem law_cons {Δ L : Ctx} {V : Ty} (cell : Cell Δ L V) (rest : Cells Δ L)
    (safe : (Cells.cons cell rest).Defined) :
    (Cells.cons cell rest).law safe =
      SFinite.bindContext (rest.law safe.2.2)
        (SFinite.bindContext (cell.kernel safe.1 safe.2.1)
          (Hom.comp (SFinite.unit _)
            (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))) := rfl

theorem extend_apply {P C : Space.{0, 0} SFinite.realSource} (kernel : Hom P (SFinite.object C))
    (law : SFinite.Law P) : SFinite.extend kernel law = SFinite.bind law kernel := rfl

theorem root_kernel {Δ L : Ctx} {stat V : Ty} (F : DrawFamily stat V) (place : Val Δ stat)
    (placeSafe : Safe place Measure.Set.univ)
    (statisticSafe : Safe (Cell.root (L := L) F place).statistic Measure.Set.univ)
    (point : (Space.product (environment Δ) (environment L)).Carrier) (statistic : (space stat).Carrier)
    (reads : Safe.Meaning.meaning place placeSafe point.1 = statistic) :
    (Cell.root (L := L) F place).kernel placeSafe statisticSafe point = F.drawLaw statistic := by
  rw [← reads]
  exact Cell.kernel_root F place placeSafe statisticSafe point.1 point.2

theorem unit_apply {P : Space.{0, 0} SFinite.realSource} (point : P.Carrier) :
    SFinite.unit P point = SFinite.pure P point := rfl

theorem cond_kernel {F : DrawFamily stat V} (chain : Chain F θ A)
    (placeSafe : Safe (Phrase.projectSecond (Phrase.var (Var.head (context := Δ)))) Measure.Set.univ)
    (statisticSafe : Safe (Phrase.pair (Phrase.var (Var.head (context := A :: L) (ty := chain.condStat)))
      (Phrase.var (Var.tail Var.head))) Measure.Set.univ)
    (statistic : (space (.product chain.rootStat chain.condStat)).Carrier)
    (residual : (environment Δ).Carrier) (child : (space A).Carrier) (latent : (environment L).Carrier) :
    Cell.kernel (Δ := .product chain.rootStat chain.condStat :: Δ) (L := A :: L)
        ⟨.product chain.condStat A, chain.cond, chain.condStat, .projectSecond (.var .head),
          .pair (.var .head) (.var (.tail .head))⟩ placeSafe statisticSafe
        ((statistic, residual), (child, latent)) =
      chain.condAt statistic.2 child :=
  congrArg (fun point => law chain.cond.draw chain.cond.drawSafe (point, ()))
    ((Safe.Rules.pair_apply _ _ statisticSafe (Safe.var _) (Safe.var _) _).trans
      (Prod.ext ((Safe.Values.var_apply _ _ _).trans
        ((Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
          (congrArg Prod.snd (Safe.Values.var_apply _ _ _)))) (Safe.Values.var_apply _ _ _)))

theorem bind_law_cons {L : Ctx} {X : Space.{0, 0} SFinite.realSource} (cell : Cell Δ L W)
    (rest : Cells Δ L) (safe : (Cells.cons cell rest).Defined) (residual : (environment Δ).Carrier)
    (kernel : Hom (environment (W :: L)) (SFinite.object X)) :
    SFinite.bind ((Cells.cons cell rest).law safe residual) kernel =
      SFinite.bind (rest.law safe.2.2 residual)
        (SFinite.bindContext
          (Hom.comp (cell.kernel safe.1 safe.2.1) (Space.pair (Hom.constant _ _ residual) (Hom.identity _)))
          (Hom.comp kernel (Space.swap _ _))) := by
  show SFinite.bind (SFinite.bindContext _ _ residual) kernel = _
  rw [SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun latent => ?_
  show SFinite.bind (SFinite.bindContext (cell.kernel safe.1 safe.2.1) _ (residual, latent)) kernel =
    SFinite.bindContext _ _ latent
  rw [SFinite.bindContext_apply, SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  show SFinite.bind (SFinite.pure (environment (W :: L)) (value, latent)) kernel = kernel (value, latent)
  exact SFinite.pure_bind _ _

def widened : (L : Ctx) → Var L V → Ty → Ctx
  | _ :: L, .head, C => V :: C :: L
  | W :: L, .tail index, C => W :: widened L index C

def widenAt (C : Ty) : (L : Ctx) → (index : Var L V) → Renaming L (widened L index C)
  | _ :: _, .head => insertSecond C
  | _ :: L, .tail index => Renaming.lift (widenAt C L index)

def widenFront (C : Ty) : (L : Ctx) → (index : Var L V) → Renaming (L ++ Δ) (widened L index C ++ Δ)
  | _ :: _, .head => insertSecond C
  | _ :: L, .tail index => Renaming.lift (widenFront C L index)

def childAt (C : Ty) : (L : Ctx) → (index : Var L V) → Var (widened L index C) C
  | _ :: _, .head => .tail .head
  | _ :: L, .tail index => .tail (childAt C L index)

noncomputable def widenEnv (C : Ty) : (L : Ctx) → (index : Var L V) →
    Hom (Space.product (space C) (environment L)) (environment (widened L index C))
  | _ :: _, .head =>
      Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
        (Space.pair (Space.first _ _) (Hom.comp (Space.second _ _) (Space.second _ _)))
  | _ :: L, .tail index =>
      Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
        (Hom.comp (widenEnv C L index) (Space.productMap (Hom.identity _) (Space.second _ _)))

theorem lookup_widenAt (C : Ty) : (L : Ctx) → (index : Var L V) → (child : (space C).Carrier) →
    (latent : (environment L).Carrier) → ∀ {ty : Ty} (boundVar : Var L ty),
      Space.Types.lookup (widenAt C L index boundVar) (widenEnv C L index (child, latent)) =
        Space.Types.lookup boundVar latent
  | _ :: _, .head, _, _, _, .head => rfl
  | _ :: _, .head, _, _, _, .tail _ => rfl
  | _ :: _, .tail _, _, _, _, .head => rfl
  | _ :: L, .tail index, child, latent, _, .tail boundVar =>
      lookup_widenAt C L index child latent.2 boundVar

theorem lookup_childAt (C : Ty) : (L : Ctx) → (index : Var L V) → (child : (space C).Carrier) →
    (latent : (environment L).Carrier) →
      Space.Types.lookup (childAt C L index) (widenEnv C L index (child, latent)) = child
  | _ :: _, .head, _, _ => rfl
  | _ :: L, .tail index, child, latent => lookup_childAt C L index child latent.2

theorem lookup_widenFront (C : Ty) (residual : (environment Δ).Carrier) : (L : Ctx) →
    (index : Var L V) → (child : (space C).Carrier) → (latent : (environment L).Carrier) →
    ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
      Space.Types.lookup (widenFront C L index boundVar)
          (joinOf (Γ₀ := Δ) (widened L index C) (widenEnv C L index (child, latent), residual)) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (latent, residual))
  | _ :: _, .head, _, _, _, .head => rfl
  | _ :: _, .head, _, _, _, .tail _ => rfl
  | _ :: _, .tail _, _, _, _, .head => rfl
  | _ :: L, .tail index, child, latent, _, .tail boundVar =>
      lookup_widenFront C residual L index child latent.2 boundVar

def _root_.RePPL.Inference.Marginal.Frame.Cell.widen (C : Ty) {L : Ctx} (index : Var L V)
    (cell : Cell Δ L W) : Cell Δ (widened L index C) W :=
  { cell with statistic := cell.statistic.rename (Renaming.lift (widenAt C L index)) }

theorem widen_kernel (C B : Ty) {L : Ctx} (index : Var L V) (cell : Cell Δ L W)
    (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (placeSafe' : Safe ((cell.weaken B).widen C index).place Measure.Set.univ)
    (statisticSafe' : Safe ((cell.weaken B).widen C index).statistic Measure.Set.univ)
    (value : (space B).Carrier) (residual : (environment Δ).Carrier) (child : (space C).Carrier)
    (latent : (environment L).Carrier) :
    ((cell.weaken B).widen C index).kernel placeSafe' statisticSafe'
        ((value, residual), widenEnv C L index (child, latent)) =
      cell.kernel placeSafe statisticSafe (residual, latent) :=
  congrArg (fun point => law cell.family.draw cell.family.drawSafe (point, ()))
    (Safe.Meaning.rename_at cell.statistic statisticSafe (Renaming.lift (widenAt C L index))
      statisticSafe' _ (Safe.Meaning.meaning cell.place placeSafe residual, latent) fun boundVar => by
        cases boundVar with
        | head => exact Safe.Meaning.weaken cell.place placeSafe placeSafe' value residual
        | tail boundVar => exact lookup_widenAt C L index child latent boundVar)

theorem behindRoot_kernel {F : DrawFamily stat V} (chain : Chain F θ A)
    (statistic : Val (param :: L) stat) (statisticSafe : Safe statistic Measure.Set.univ)
    (placeSafe : Safe (Phrase.var (Var.head (context := Δ) (ty := .product param θ))) Measure.Set.univ)
    (cellSafe : Safe (Phrase.projectFirst (chain.behind (θ := θ) statistic)) Measure.Set.univ)
    (place : (space param).Carrier) (parameter : (space θ).Carrier)
    (residual : (environment Δ).Carrier) (latent : (environment L).Carrier) :
    Cell.kernel (Δ := .product param θ :: Δ) (L := L)
        ⟨chain.rootStat, chain.root, .product param θ, .var .head,
          .projectFirst (chain.behind statistic)⟩ placeSafe cellSafe
        (((place, parameter), residual), latent) =
      chain.root.drawLaw
        (chain.extendAt (Safe.Meaning.meaning statistic statisticSafe (place, latent)) parameter).1 :=
  congrArg (fun point => law chain.root.draw chain.root.drawSafe (point, ()))
    ((Safe.Rules.projectFirst_apply _ cellSafe (chain.behind_safe statisticSafe) _).trans
      (congrArg Prod.fst
        ((congrArg (fun head => Safe.Meaning.meaning (chain.behind statistic)
            (chain.behind_safe statisticSafe) (head, latent)) (Safe.Values.var_apply _ _ _)).trans
          (chain.meaning_behind statistic statisticSafe _ place parameter latent))))

theorem behindCond_kernel {F : DrawFamily stat V} (chain : Chain F θ A)
    (statistic : Val (param :: L) stat) (statisticSafe : Safe statistic Measure.Set.univ)
    (placeSafe : Safe (Phrase.var (Var.head (context := Δ) (ty := .product param θ))) Measure.Set.univ)
    (cellSafe : Safe (Phrase.pair
      (Phrase.projectSecond ((chain.behind (θ := θ) statistic).rename (insertSecond A)))
      (Phrase.var (Var.tail Var.head))) Measure.Set.univ)
    (place : (space param).Carrier) (parameter : (space θ).Carrier)
    (residual : (environment Δ).Carrier) (child : (space A).Carrier)
    (latent : (environment L).Carrier) :
    Cell.kernel (Δ := .product param θ :: Δ) (L := A :: L)
        ⟨.product chain.condStat A, chain.cond, .product param θ, .var .head,
          .pair (.projectSecond ((chain.behind statistic).rename (insertSecond A)))
            (.var (.tail .head))⟩ placeSafe cellSafe
        (((place, parameter), residual), (child, latent)) =
      chain.condAt
        (chain.extendAt (Safe.Meaning.meaning statistic statisticSafe (place, latent)) parameter).2
        child :=
  have renamed : Safe ((chain.behind (θ := θ) statistic).rename (insertSecond A)) Measure.Set.univ :=
    Safe.rename _ _ (chain.behind_safe statisticSafe)
  congrArg (fun point => law chain.cond.draw chain.cond.drawSafe (point, ()))
    ((Safe.Rules.pair_apply _ _ cellSafe (Safe.projectSecond renamed) (Safe.var _) _).trans
      (Prod.ext
        ((Safe.Rules.projectSecond_apply _ _ renamed _).trans
          (congrArg Prod.snd
            ((Safe.Meaning.rename_at (chain.behind statistic) (chain.behind_safe statisticSafe)
              (insertSecond A) renamed
              (Safe.Meaning.meaning (Phrase.var (Var.head (context := Δ) (ty := .product param θ)))
                placeSafe ((place, parameter), residual), (child, latent))
              ((place, parameter), latent) fun
                | .head =>
                    Safe.Values.var_apply (Var.head (context := Δ) (ty := .product param θ))
                      placeSafe ((place, parameter), residual)
                | .tail _ => rfl).trans
              (chain.meaning_behind statistic statisticSafe _ place parameter latent))))
        (Safe.Values.var_apply _ _ _)))

inductive Cells.Extended {F : DrawFamily stat V} (chain : Chain F θ A) (parameter : Val Δ θ) :
    {K : Ty} → Val Δ K → {L : Ctx} → Cells Δ L → (index : Var L V) →
      Cells (K :: Δ) (widened L index A) → Prop
  | head {place : Val Δ stat} {L : Ctx} {rest : Cells Δ L} :
      Extended chain parameter (chain.extend.subst (two place parameter))
        (.cons (Cell.root F place) rest) .head
        (.cons ⟨.product chain.condStat A, chain.cond, chain.condStat, .projectSecond (.var .head),
            .pair (.var .head) (.var (.tail .head))⟩
          (.cons (Cell.root chain.root (.projectFirst (.var .head))) (rest.weaken _)))
  | behind {param : Ty} {place : Val Δ param} {L : Ctx} {statistic : Val (param :: L) stat}
      {rest : Cells Δ L} :
      Extended chain parameter (.pair place parameter)
        (.cons ⟨stat, F, param, place, statistic⟩ rest) .head
        (.cons ⟨.product chain.condStat A, chain.cond, .product param θ, .var .head,
            .pair (.projectSecond ((chain.behind statistic).rename (insertSecond A)))
              (.var (.tail .head))⟩
          (.cons ⟨chain.rootStat, chain.root, .product param θ, .var .head,
            .projectFirst (chain.behind statistic)⟩ (rest.weaken _)))
  | tail {K W : Ty} {carried : Val Δ K} {L : Ctx} {cell : Cell Δ L W} {rest : Cells Δ L}
      {index : Var L V} {rest' : Cells (K :: Δ) (widened L index A)} :
      Extended chain parameter carried rest index rest' →
        Extended chain parameter carried (.cons cell rest) (.tail index)
          (.cons ((cell.weaken _).widen A index) rest')

section Extended

variable {F : DrawFamily stat V} {chain : Chain F θ A} {parameter : Val Δ θ} {carried : Val Δ K}
  {cells : Cells Δ L} {index : Var L V} {cells' : Cells (K :: Δ) (widened L index A)}

theorem Cells.Extended.carriedSafe (extended : Cells.Extended chain parameter carried cells index cells')
    (parameterSafe : Safe parameter Measure.Set.univ) :
    cells.Defined → Safe carried Measure.Set.univ := by
  induction extended with
  | head =>
      exact fun safe => Safe.subst _ _ (fun
        | .head => safe.1
        | .tail .head => parameterSafe) chain.extendSafe
  | behind => exact fun safe => Safe.pair safe.1 parameterSafe
  | tail _ inner => exact fun safe => inner safe.2.2

theorem Cells.Extended.defined (extended : Cells.Extended chain parameter carried cells index cells') :
    cells.Defined → cells'.Defined := by
  induction extended with
  | @head place L rest =>
      exact fun safe => ⟨Safe.projectSecond (Safe.var _), Safe.pair (Safe.var _) (Safe.var _),
        Safe.projectFirst (Safe.var _), Safe.var _, rest.safe_weaken _ safe.2.2⟩
  | @behind param place L statistic rest =>
      exact fun safe => ⟨Safe.var _,
        Safe.pair (Safe.projectSecond (Safe.rename _ _ (chain.behind_safe safe.2.1))) (Safe.var _),
        Safe.var _, Safe.projectFirst (chain.behind_safe safe.2.1), rest.safe_weaken _ safe.2.2⟩
  | @tail K W carried L cell rest index rest' _ inner =>
      exact fun safe => ⟨Safe.rename cell.place (Renaming.weaken _) safe.1,
        Safe.rename _ _ safe.2.1, inner safe.2.2⟩

theorem flip_law {X : Space.{0, 0} SFinite.realSource} (chain : Chain F θ A) (flips : chain.Flips)
    (parent : Cell Δ L V) (root : Cell (K :: Δ) L A) (cond : Cell (K :: Δ) (A :: L) V)
    (rest : Cells Δ L) (parameter : (space θ).Carrier) (carried : (space K).Carrier)
    (residual : (environment Δ).Carrier)
    (statistic : (environment L).Carrier → (space stat).Carrier)
    (safe : (Cells.cons parent rest).Defined)
    (safe' : (Cells.cons cond (.cons root (rest.weaken K))).Defined)
    (parentReads : ∀ latent,
      parent.kernel safe.1 safe.2.1 (residual, latent) = F.drawLaw (statistic latent))
    (rootReads : ∀ latent,
      root.kernel safe'.2.2.1 safe'.2.2.2.1 ((carried, residual), latent) =
        chain.root.drawLaw (chain.extendAt (statistic latent) parameter).1)
    (condReads : ∀ latent child,
      cond.kernel safe'.1 safe'.2.1 ((carried, residual), (child, latent)) =
        chain.condAt (chain.extendAt (statistic latent) parameter).2 child)
    (kernel : Hom (environment (V :: A :: L)) (SFinite.object X)) :
    SFinite.bind (Cells.law _ safe' (carried, residual)) kernel =
      SFinite.bind (Cells.law _ safe residual)
        (SFinite.bindContext
          (Hom.comp (chain.kernelAt parameter) (Space.Types.lookup (Var.head : Var (V :: L) V)))
          (Hom.comp kernel (Hom.comp (widenEnv A (V :: L) .head) (Space.swap _ _)))) := by
  refine (bind_law_cons _ _ safe' _ kernel).trans ?_
  refine (bind_law_cons _ _ safe'.2.2 _ _).trans ?_
  refine Eq.trans ?_ (bind_law_cons _ _ safe residual _).symm
  rw [Cells.law_weaken _ rest safe.2.2 _ _ residual]
  refine SFinite.bind_congr rfl fun latent => ?_
  refine (SFinite.bindContext_apply _ _ _).trans (Eq.trans ?_ (SFinite.bindContext_apply _ _ _).symm)
  let read : Hom (Space.product (space A) (space V)) (SFinite.object X) :=
    Hom.comp kernel
      (Space.pair (Space.second _ _) (Space.pair (Space.first _ _) (Hom.constant _ _ latent)))
  have flipped := (flips (statistic latent) parameter).read read
  refine Eq.trans ?_ (flipped.symm.trans ?_)
  · refine SFinite.bind_congr (rootReads latent) fun child => ?_
    rw [Space.curry_apply, Hom.comp_apply, SFinite.bindContext_apply, SFinite.bindContext_apply]
    exact SFinite.bind_congr (condReads latent child) fun _ => rfl
  · refine SFinite.bind_congr (parentReads latent).symm fun parent => ?_
    rw [Space.curry_apply, Hom.comp_apply, SFinite.bindContext_apply, SFinite.bindContext_apply]
    exact SFinite.bind_congr rfl fun _ => rfl

theorem tail_law {X : Space.{0, 0} SFinite.realSource} (chain : Chain F θ A) (parameter : (space θ).Carrier)
    (cell : Cell Δ L W) (rest : Cells Δ L) (index : Var L V)
    (rest' : Cells (K :: Δ) (widened L index A))
    (statistic : (space K).Carrier)
    (safe : (Cells.cons cell rest).Defined)
    (safe' : (Cells.cons ((cell.weaken K).widen A index) rest').Defined)
    (residual : (environment Δ).Carrier)
    (inner : ∀ kernel : Hom (environment (widened L index A)) (SFinite.object X),
      SFinite.bind (rest'.law safe'.2.2 (statistic, residual)) kernel =
        SFinite.bind (rest.law safe.2.2 residual)
          (SFinite.bindContext (Hom.comp (chain.kernelAt parameter) (Space.Types.lookup index))
            (Hom.comp kernel (Hom.comp (widenEnv A L index) (Space.swap _ _)))))
    (kernel : Hom (environment (W :: widened L index A)) (SFinite.object X)) :
    SFinite.bind (Cells.law _ safe' (statistic, residual)) kernel =
      SFinite.bind (Cells.law _ safe residual)
        (SFinite.bindContext
          (Hom.comp (chain.kernelAt parameter) (Space.Types.lookup (Var.tail index : Var (W :: L) V)))
          (Hom.comp kernel (Hom.comp (widenEnv A (W :: L) (.tail index)) (Space.swap _ _)))) := by
  refine (bind_law_cons _ _ safe' _ kernel).trans ?_
  refine (inner _).trans ?_
  refine Eq.trans ?_ (bind_law_cons _ _ safe residual _).symm
  refine SFinite.bind_congr rfl fun latent => ?_
  refine (SFinite.bindContext_apply _ _ _).trans (Eq.trans ?_ (SFinite.bindContext_apply _ _ _).symm)
  let drawChild : SFinite.Law (space A) :=
    chain.kernelAt parameter (Space.Types.lookup index latent)
  let drawCell : SFinite.Law (space W) := cell.kernel safe.1 safe.2.1 (residual, latent)
  let family : Hom (Space.product (space A) (space W)) (SFinite.object X) :=
    Hom.comp kernel (Space.pair (Space.second _ _)
      (Hom.comp (widenEnv A L index) (Space.pair (Space.first _ _) (Hom.constant _ _ latent))))
  refine Eq.trans ?_ ((SFinite.bind_comm drawChild drawCell family).trans ?_)
  · refine SFinite.bind_congr rfl fun child => ?_
    rw [Space.curry_apply, Hom.comp_apply, Hom.comp_apply, SFinite.bindContext_apply,
      SFinite.bindContext_apply]
    exact SFinite.bind_congr
      (widen_kernel A _ index cell safe.1 safe.2.1 safe'.1 safe'.2.1 _ residual child latent)
      fun _ => rfl
  · refine SFinite.bind_congr rfl fun value => ?_
    rw [Space.curry_apply, Hom.comp_apply, SFinite.bindContext_apply, SFinite.bindContext_apply]
    exact SFinite.bind_congr rfl fun _ => rfl

theorem Cells.Extended.law {X : Space.{0, 0} SFinite.realSource}
    (extended : Cells.Extended chain parameter carried cells index cells') (flips : chain.Flips)
    (parameterSafe : Safe parameter Measure.Set.univ) :
    ∀ (carriedSafe : Safe carried Measure.Set.univ) (safe : cells.Defined) (safe' : cells'.Defined)
      (residual : (environment Δ).Carrier)
      (kernel : Hom (environment (widened L index A)) (SFinite.object X)),
      SFinite.bind (cells'.law safe'
          (Safe.Meaning.meaning carried carriedSafe residual, residual)) kernel =
        SFinite.bind (cells.law safe residual)
          (SFinite.bindContext
            (Hom.comp (chain.kernelAt (Safe.Meaning.meaning parameter parameterSafe residual))
              (Space.Types.lookup index))
            (Hom.comp kernel (Hom.comp (widenEnv A L index) (Space.swap _ _)))) := by
  induction extended with
  | @head place L rest =>
      intro carriedSafe safe safe' residual kernel
      rw [Safe.Meaning.subst_at chain.extend chain.extendSafe (two place parameter)
        (fun | .head => safe.1 | .tail .head => parameterSafe) carriedSafe residual
        (Safe.Meaning.meaning place safe.1 residual,
          (Safe.Meaning.meaning parameter parameterSafe residual, ()))
        (fun | .head => rfl | .tail .head => rfl)]
      exact flip_law chain flips _ _ _ rest _
        (chain.extendAt (Safe.Meaning.meaning place safe.1 residual)
          (Safe.Meaning.meaning parameter parameterSafe residual)) residual
        (fun _ => Safe.Meaning.meaning place safe.1 residual) safe safe'
        (fun latent => root_kernel F place safe.1 safe.2.1 (residual, latent) _ rfl)
        (fun _ => root_kernel chain.root (.projectFirst (.var .head)) _ _ _ _
          ((Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
            (congrArg Prod.fst (Safe.Values.var_apply _ _ _))))
        (fun latent child => cond_kernel chain _ _ _ residual child latent) kernel
  | @behind param place L statistic rest =>
      intro carriedSafe safe safe' residual kernel
      rw [Safe.Rules.pair_apply place parameter carriedSafe safe.1 parameterSafe residual]
      exact flip_law (K := .product param θ) chain flips _ _ _ rest _
        (Safe.Meaning.meaning place safe.1 residual,
          Safe.Meaning.meaning parameter parameterSafe residual) residual
        (fun latent => Safe.Meaning.meaning statistic safe.2.1
          (Safe.Meaning.meaning place safe.1 residual, latent)) safe safe'
        (fun _ => rfl)
        (fun latent => behindRoot_kernel chain statistic safe.2.1 _ _ _ _ residual latent)
        (fun latent child => behindCond_kernel chain statistic safe.2.1 _ _ _ _ residual child latent)
        kernel
  | @tail K W carried L cell rest index rest' _ inner =>
      exact fun carriedSafe safe safe' residual kernel =>
        tail_law chain _ cell rest index rest' _ safe safe' residual
          (inner carriedSafe safe.2.2 safe'.2.2 residual) kernel

end Extended

theorem extend_entry {F : DrawFamily stat V} {b : Frame Δ Γ} {M : Code Γ g A}
    (chain : Chain F θ A) {parameter : Val Δ θ} {index : Var b.latents V} {carried : Val Δ K}
    {cells' : Cells (K :: Δ) (widened b.latents index A)}
    (chains : ChainsAs b M index chain.kernel parameter) (flips : chain.Flips)
    (extended : Cells.Extended chain parameter carried b.cells index cells')
    (carriedSafe : Safe carried Measure.Set.univ) (safe : b.Defined)
    (weakened : (b.reads.weaken K).Defined)
    (safe' : Frame.Defined (Γ := A :: Γ) ⟨widened b.latents index A, cells',
      .cons (.var (inFront (childAt A b.latents index)))
        ((b.reads.weaken _).rename (widenFront A b.latents index) id)⟩)
    (residual : (environment Δ).Carrier) :
    (Frame.drawn _ safe').entry (Safe.Meaning.meaning carried carriedSafe residual, residual) =
      SFinite.bind ((Frame.drawn _ safe).cells residual)
        (Hom.comp (kept M chains.sourceSafe (Hom.identity _)) ((Frame.drawn _ safe).readAt residual)) := by
  rw [Drawn.entry_apply]
  refine (extended.law flips chains.parameterSafe carriedSafe safe.cells safe'.cells residual _).trans ?_
  refine SFinite.bind_congr rfl fun latent => ?_
  refine ((SFinite.bindContext_apply _ _ _).trans ?_).trans
    (kept_apply M chains.sourceSafe (Hom.identity _) ((b.drawn safe).readAt residual latent)).symm
  refine SFinite.bind_congr
    ((chain.kernelAt_apply _ _).trans (chains.chains safe residual latent).symm) fun child => ?_
  show SFinite.pure _ _ = SFinite.pure _ _
  refine congrArg (SFinite.pure _) (Prod.ext ?_ ?_)
  · exact (Safe.Values.var_apply _ _ _).trans ((lookup_inFront _ _).trans
      ((congrArg (Space.Types.lookup (childAt A b.latents index)) (frontOf_joinOf _ _ _)).trans
        (lookup_childAt A b.latents index child latent)))
  · exact (Reads.env_rename (widenFront A b.latents index) id _ _ latent _
      (lookup_widenFront A _ b.latents index child latent) (fun _ => rfl) _ weakened
      safe'.reads.2).trans (Reads.env_weaken _ b.reads safe.reads weakened latent _ residual)

theorem J.extend {F : DrawFamily stat V} {b : Frame Δ Γ} {M : Code Γ g A}
    (chain : Chain F θ A) {parameter : Val Δ θ} {index : Var b.latents V} {carried : Val Δ K}
    {cells' : Cells (K :: Δ) (widened b.latents index A)}
    (chains : ChainsAs b M index chain.kernel parameter) (flips : chain.Flips)
    (extended : Cells.Extended chain parameter carried b.cells index cells') :
    J .refl .refl b M (Phrase.ret carried)
      ⟨widened b.latents index A, cells',
        .cons (.var (inFront (childAt A b.latents index)))
          ((b.reads.weaken _).rename (widenFront A b.latents index) id)⟩ := by
  refine ⟨fun safe => ?_⟩
  have carriedSafe : Safe carried Measure.Set.univ :=
    extended.carriedSafe chains.parameterSafe safe.cells
  have weakened : (b.reads.weaken K).Defined := Reads.safe_rename _ _ b.reads safe.reads
  have safe' : Frame.Defined (Γ := A :: Γ) ⟨widened b.latents index A, cells',
      .cons (.var (inFront (childAt A b.latents index)))
        ((b.reads.weaken _).rename (widenFront A b.latents index) id)⟩ :=
    ⟨extended.defined safe.cells, Safe.var _, Reads.safe_rename _ _ _ weakened⟩
  refine ⟨safe', ?_⟩
  refine Marg.of_ret chains.sourceSafe _ carriedSafe (fun residual _ => ?_) fun _ _ => trivial
  rw [Drawn.bind_entry]
  exact extend_entry chain chains flips extended carriedSafe safe weakened safe' residual

end RePPL.Inference.Marginal.Frame.Extend
