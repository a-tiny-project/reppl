module
import RePPL.Ch.Surface
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.Marginal.CellTable
public import RePPL.Inference.Marginal.Frame
public import RePPL.Ch.Meaning.Safe.PartialRenaming

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Table

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Meaning.FirstOrder.MemoCache (keyedCacheTy)
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append RePPL.Inference.Marginal.KeyedTable
open RePPL.Inference.Marginal.CellCode (CellFamily TableStat)

variable {Γ Δ : Ctx} {key stat value obs : Ty}
  (keyType : Key key)
  (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)
  [DecidableEq (space key).Carrier]

abbrev emptyTable (place : Val Δ stat) : Val Δ (TableStat key stat value) := ch% ([], place)

omit [DecidableEq (space key).Carrier] in
theorem dropKey_agrees {k : (space key).Carrier} {input : (environment Γ).Carrier} :
    ∀ {ty : Ty} (boundVar : Var (key :: Γ) ty) (image : Var Γ ty),
      dropFront (Δ := Γ) [key] boundVar = some image →
        Space.Types.lookup boundVar ((k, input) : (environment (key :: Γ)).Carrier) =
          Space.Types.lookup image input
  | _, .head, _, found => nomatch found
  | _, .tail _, _, found => by cases found; rfl

theorem tableCell_empty (statistic : (space stat).Carrier) (at_ : (space key).Carrier) :
    RePPL.Inference.Marginal.CellFamily.tableCell keyType
        ((FirstOrder.List.encode (element := .product key (.sum stat value)) [], statistic) :
          (space (TableStat key stat value)).Carrier) at_ = Sum.inl statistic := by
  rw [RePPL.Inference.Marginal.CellFamily.tableCell, FirstOrder.List.decode_encode, KeyedStore.read_empty]
  rfl

omit [DecidableEq (space key).Carrier] in
theorem emptyTable_meaning (place : Val Δ stat) (placeSafe : Safe place Measure.Set.univ)
    (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (emptyTable (key := key) (value := value) place) (Safe.pair Safe.listNil placeSafe) residual =
      (FirstOrder.List.encode (element := .product key (.sum stat value)) [],
        Safe.Meaning.meaning place placeSafe residual) := by
  rw [Safe.Rules.pair_apply _ _ _ Safe.listNil placeSafe, Safe.Rules.listNil_apply]

theorem draws_table {b : Frame Δ Γ} {body : Code (key :: Γ) .prob value} {inner : Code Γ .prob value}
    {place : Val Δ stat}
    (ignoresKey : PartialRenaming.renameOption body (dropFront (Δ := Γ) [key]) = some inner)
    (draws : DrawsAs b inner F.toDrawFamily place (.var .head))
    (bodySafe : Safe body Measure.Set.univ := by safe) :
    DrawsAs b (Code.mem keyType body) (F.table keyType valueEvidence).toDrawFamily
      (emptyTable place) (.var .head) := by
  refine DrawsAs.root (Safe.mem_firstOrder keyType bodySafe valueEvidence)
    (Safe.pair Safe.listNil draws.placeSafe) fun safe residual latent => ?_
  refine (TableLatent.mem_law keyType valueEvidence bodySafe F.drawProb
    (RePPL.Inference.Marginal.CellFamily.tableGet keyType) ((b.drawn safe).read (latent, residual))
    (Safe.Meaning.meaning (emptyTable place) (Safe.pair Safe.listNil draws.placeSafe) residual, ())
    fun k => ?_).trans (F.table_drawLaw keyType valueEvidence _).symm
  rw [Safe.PartialRenaming.meaning_at body inner _ ignoresKey bodySafe draws.sourceSafe
    (k, (b.drawn safe).read (latent, residual)) ((b.drawn safe).read (latent, residual)) dropKey_agrees,
    RePPL.Inference.Marginal.CellFamily.tableGet_apply, emptyTable_meaning place draws.placeSafe residual, tableCell_empty]
  exact Space.Monad.Laws.embed_injective .prob (space value) (draws.root_draws safe residual latent)

omit [DecidableEq (space key).Carrier] in
theorem lookup_dropFront {L : Ctx} {ty : Ty} (boundVar : Var (L ++ Δ) ty) (image : Var Δ ty)
    (found : dropFront L boundVar = some image) (latent : (environment L).Carrier)
    (residual : (environment Δ).Carrier) :
    Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (latent, residual)) = Space.Types.lookup image residual := by
  rw [← inBack_of_dropFront L boundVar image found, lookup_inBack, backOf_joinOf]

omit [DecidableEq (space key).Carrier] in

theorem ScoresAt.atKey {b : Frame Δ Γ} {weight : Val Γ (.real .nonneg)}
    {table : Val (b.latents ++ Δ) (.arrow key value)} {at_ : Val (b.latents ++ Δ) key}
    {observation : Val (b.latents ++ Δ) obs}
    (scores : ScoresAt b weight (.app table at_) F.likelihood observation) :
    ScoresAt b weight table (F.table keyType valueEvidence).likelihood
      (.pair at_ observation) where
  weightSafe := scores.weightSafe
  readingSafe safe := Safe.app_function (scores.readingSafe safe)
  likelihoodSafe := (F.table keyType valueEvidence).likelihoodSafe
  observationSafe safe := Safe.pair (Safe.app_argument (scores.readingSafe safe)) (scores.observationSafe safe)
  scores safe residual latent := by
    have tableSafe : Safe table Measure.Set.univ := Safe.app_function (scores.readingSafe safe)
    have atSafe : Safe at_ Measure.Set.univ := Safe.app_argument (scores.readingSafe safe)
    have observationSafe := scores.observationSafe safe
    refine (scores.scores safe residual latent).trans ?_
    rw [Safe.Rules.pair_apply _ _ _ atSafe observationSafe]
    refine Eq.trans ?_ (Safe.Meaning.subst_at F.likelihood F.likelihoodSafe RePPL.Inference.Marginal.CellFamily.tableAt
      RePPL.Inference.Marginal.CellFamily.tableAt_images (F.table keyType valueEvidence).likelihoodSafe
      (Safe.Meaning.meaning table tableSafe (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
        ((Safe.Meaning.meaning at_ atSafe (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
          Safe.Meaning.meaning observation observationSafe (joinOf (Γ₀ := Δ) b.latents (latent, residual))), ()))
      (Safe.Meaning.meaning table tableSafe (joinOf (Γ₀ := Δ) b.latents (latent, residual))
          (Safe.Meaning.meaning at_ atSafe (joinOf (Γ₀ := Δ) b.latents (latent, residual))),
        (Safe.Meaning.meaning observation observationSafe (joinOf (Γ₀ := Δ) b.latents (latent, residual)), ()))
      fun | .head => by simp (disch := safe) only [RePPL.Inference.Marginal.CellFamily.tableAt, meaning_simps]
          | .tail .head => by simp (disch := safe) only [RePPL.Inference.Marginal.CellFamily.tableAt, meaning_simps]).symm
    rw [Safe.Values.app_apply _ _ _ tableSafe atSafe]

end RePPL.Inference.Marginal.Frame.Table
