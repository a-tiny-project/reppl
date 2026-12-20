module
import RePPL.Ch.Meaning.Safe.Reading

public import RePPL.Inference.Marginal.Network.Place
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Prune
public import RePPL.Inference.Marginal.Frame.Forward
public import RePPL.Inference.Marginal.Frame.Thin
public import RePPL.Inference.Marginal.Frame.Exchange
public import RePPL.Ch.Syntax.Binding.Drops

@[expose] public section

set_option autoImplicit false

/-!
# A network cell cut to its newest nodes

A frame whose head cell is a network of `keep + turn` nodes, read only at
places from `turn` on, is the frame whose head cell is the network of the
newest `keep` nodes (`same_of_newest`): the node at place `turn + index` is
the node at place `index` of the newest (`dropped_place`). A loop whose state
is the nodes drawn in its turn returns to a network of one size this way.
-/

namespace RePPL.Inference.Marginal.Network

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Ch.Meaning.Space.Append (joinOf)
open RePPL.Distributions.Functions.List (reals)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier)
open RePPL.Inference.Marginal.Distributions.GaussianVector (Nodes Rows onto onto_safe fitDraws dropAt
  dropAt_atomic dropFront_reals newestFit newestFit_safe fitDraws_newest)
open Probability.Analysis.Gaussian (entry)
open Probability.Measure.Real (Carrier)
open RePPL.Inference.Marginal.Frame.Forward (Stepped same_of_stepped)

theorem entry_drop (values : List Carrier) (turn index : Nat) :
    entry (values.drop turn) index = entry values (turn + index) := by
  unfold entry
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

variable {L Δ : Ctx}

/-- The node at `turn + index` is the node at `index` of the nodes without
their first `turn`. -/
theorem dropped_place (turn index : Nat)
    (safe : Safe (placeAt (turn + index) (.head : Var (Nodes :: (L ++ Δ)) Nodes)) Measure.Set.univ)
    (safe' : Safe (placeAt index (.head : Var (Nodes :: (L ++ Δ)) Nodes)) Measure.Set.univ)
    (head : (space Nodes).Carrier) (rest : (environment (L ++ Δ)).Carrier) :
    Safe.Meaning.meaning (placeAt (turn + index) (.head : Var (Nodes :: (L ++ Δ)) Nodes)) safe
        (head, rest) =
      Safe.Meaning.meaning (placeAt index (.head : Var (Nodes :: (L ++ Δ)) Nodes)) safe'
        (dropAt turn head, rest) := by
  refine Subtype.ext ?_
  rw [placeAt_apply, placeAt_apply]
  show entry (reals (Space.Comparison.toAtomic listCarrier head)) (turn + index) =
    entry (reals (Space.Comparison.toAtomic listCarrier (dropAt turn head))) index
  rw [dropAt_atomic, dropFront_reals, entry_drop]

/-- The cell of the newest `keep` nodes of a network cell. -/
noncomputable abbrev newestCell {param : Ty} (keep count : Nat) (place : Val Δ param)
    (statistic : Val (param :: L) Rows) : Cell Δ L Nodes :=
  ⟨Rows, fitDraws keep, param, place, (newestFit keep count).subst (onto statistic)⟩

/-- NEWEST. A network cell of `keep + turn` nodes is cut to its newest `keep`,
under reads carried along the cut. -/
theorem same_of_newest (keep turn : Nat) {param : Ty} {place : Val Δ param}
    {statistic : Val (param :: L) Rows} {rest : Cells Δ L} {Γ : Ctx}
    {reads reads' : Reads Δ (Nodes :: L) Γ} (stepped : Stepped (dropAt turn) reads reads') :
    Frame.Same
      (⟨Nodes :: L, .cons ⟨Rows, fitDraws (keep + turn), param, place, statistic⟩ rest, reads⟩ :
        Frame Δ Γ)
      ⟨Nodes :: L, .cons (newestCell keep (keep + turn) place statistic) rest, reads'⟩ :=
  same_of_stepped (dropAt turn)
    (fun placeSafe statisticSafe =>
      ⟨placeSafe, Safe.subst _ _ (onto_safe statisticSafe) (newestFit_safe keep (keep + turn))⟩)
    (fun placeSafe statisticSafe _ statisticSafe' residual latent =>
      (fitDraws_newest keep turn _).trans
        (congrArg (fitDraws keep).drawLaw
          (Safe.Meaning.subst_at (newestFit keep (keep + turn)) (newestFit_safe keep (keep + turn))
            (onto statistic) (onto_safe statisticSafe) statisticSafe' _
            (Safe.Meaning.meaning statistic statisticSafe
              (Safe.Meaning.meaning place placeSafe residual, latent), ()) fun
            | .head => rfl).symm))
    stepped

/-- NEWEST, at a root. A root network cell of `keep + turn` nodes is cut to the
root cell of its newest `keep`, at the rows `newestFit` gives its place. -/
theorem same_of_newest_root (keep turn : Nat) {place : Val Δ Rows} {rest : Cells Δ L} {Γ : Ctx}
    {reads reads' : Reads Δ (Nodes :: L) Γ} (stepped : Stepped (dropAt turn) reads reads') :
    Frame.Same
      (⟨Nodes :: L, .cons (Cell.root (fitDraws (keep + turn)) place) rest, reads⟩ : Frame Δ Γ)
      ⟨Nodes :: L,
        .cons (Cell.root (fitDraws keep) ((newestFit keep (keep + turn)).subst (onto place))) rest,
        reads'⟩ :=
  same_of_stepped (dropAt turn)
    (fun placeSafe _ =>
      ⟨Safe.subst _ _ (onto_safe placeSafe) (newestFit_safe keep (keep + turn)), Safe.var _⟩)
    (fun placeSafe statisticSafe placeSafe' statisticSafe' residual latent => by
      refine (congrArg (fun law => SFinite.bind law (Hom.comp (SFinite.unit _) (dropAt turn)))
        (Cell.kernel_root (L := L) (fitDraws (keep + turn)) place placeSafe statisticSafe residual
          latent)).trans ?_
      refine Eq.trans ?_ (Cell.kernel_root (L := L) (fitDraws keep) _ placeSafe' statisticSafe'
        residual latent).symm
      exact (fitDraws_newest keep turn _).trans
        (congrArg (fitDraws keep).drawLaw
          (Safe.Meaning.subst_at (newestFit keep (keep + turn)) (newestFit_safe keep (keep + turn))
            (onto place) (onto_safe placeSafe) placeSafe' _
            (Safe.Meaning.meaning place placeSafe residual, ()) fun
            | .head => rfl).symm))
    stepped

/-- A pair of reads is carried when both of its parts are. -/
theorem stepped_pair {carry : Hom (space Nodes) (space Nodes)} {A B : Ty}
    {first : Val (Nodes :: (L ++ Δ)) A} {second : Val (Nodes :: (L ++ Δ)) B}
    {first' : Val (Nodes :: (L ++ Δ)) A} {second' : Val (Nodes :: (L ++ Δ)) B}
    (firstSafe' : Safe first' Measure.Set.univ) (secondSafe' : Safe second' Measure.Set.univ)
    (firsts : ∀ (safe : Safe first Measure.Set.univ) (safe' : Safe first' Measure.Set.univ)
      (head : (space Nodes).Carrier) (rest : (environment (L ++ Δ)).Carrier),
      Safe.Meaning.meaning first safe (head, rest) = Safe.Meaning.meaning first' safe' (carry head, rest))
    (seconds : ∀ (safe : Safe second Measure.Set.univ) (safe' : Safe second' Measure.Set.univ)
      (head : (space Nodes).Carrier) (rest : (environment (L ++ Δ)).Carrier),
      Safe.Meaning.meaning second safe (head, rest) =
        Safe.Meaning.meaning second' safe' (carry head, rest))
    (safe : Safe (Val.pair first second) Measure.Set.univ)
    (safe' : Safe (Val.pair first' second') Measure.Set.univ)
    (head : (space Nodes).Carrier) (rest : (environment (L ++ Δ)).Carrier) :
    Safe.Meaning.meaning (Val.pair first second) safe (head, rest) =
      Safe.Meaning.meaning (Val.pair first' second') safe' (carry head, rest) := by
  rw [Safe.Rules.pair_apply first second safe (Safe.pair_first safe) (Safe.pair_second safe),
    Safe.Rules.pair_apply first' second' safe' firstSafe' secondSafe']
  exact Prod.ext (firsts _ _ head rest) (seconds _ _ head rest)

theorem stepped_weaken {carry : Hom (space Nodes) (space Nodes)} {A : Ty}
    {value : Val (L ++ Δ) A} (valSafe : Safe value Measure.Set.univ)
    (safe : Safe (value.weaken Nodes) Measure.Set.univ)
    (safe' : Safe (value.weaken Nodes) Measure.Set.univ)
    (head : (space Nodes).Carrier) (rest : (environment (L ++ Δ)).Carrier) :
    Safe.Meaning.meaning (value.weaken Nodes) safe (head, rest) =
      Safe.Meaning.meaning (value.weaken Nodes) safe' (carry head, rest) :=
  (Safe.Meaning.weaken value valSafe safe head rest).trans
    (Safe.Meaning.weaken value valSafe safe' (carry head) rest).symm

theorem stepped_of_drops {carry : Hom (space Nodes) (space Nodes)} {A : Ty}
    {value : Val (Nodes :: (L ++ Δ)) A} {erased : Val (L ++ Δ) A}
    (drops : Drops (Nodes :: (L ++ Δ)) (L ++ Δ)
      (Drops.Thin.drop (L ++ Δ) (L ++ Δ) Nodes (Drops.Thin.refl (L ++ Δ))) (.val A) value erased)
    (erasedSafe : Safe erased Measure.Set.univ)
    (safe : Safe value Measure.Set.univ) (safe' : Safe value Measure.Set.univ)
    (head : (space Nodes).Carrier) (rest : (environment (L ++ Δ)).Carrier) :
    Safe.Meaning.meaning value safe (head, rest) =
      Safe.Meaning.meaning value safe' (carry head, rest) := by
  have hEq : erased.weaken Nodes = value :=
    PartialRenaming.rename_of_renameOption value _ Var.tail
      (fun v v' hv => by
        cases v with
        | head => cases hv
        | tail w =>
            change some w = some v' at hv
            cases hv
            rfl)
      (Drops.sound drops)
  subst hEq
  exact stepped_weaken erasedSafe safe safe' head rest

def dropThinToRenaming : {Γ Γ' : Ctx} → Drops.Thin Γ Γ' → Renaming Γ' Γ
  | _, _, .refl _, _, v => v
  | _, _, .keep _ _ _ _, _, .head => .head
  | _, _, .keep _ _ _ kept, _, .tail v => .tail (dropThinToRenaming kept v)
  | _, _, .drop _ _ _ kept, _, v => .tail (dropThinToRenaming kept v)

noncomputable def dropThinEnv : {Γ Γ' : Ctx} → Drops.Thin Γ Γ' → Hom (environment Γ) (environment Γ')
  | _, _, .refl _ => Hom.identity _
  | _, _, .keep _ _ _ kept => Space.productMap (Hom.identity _) (dropThinEnv kept)
  | _, _, .drop _ _ _ kept => Hom.comp (dropThinEnv kept) (Space.second _ _)

private theorem dropThin_lookup_env : {Γ Γ' : Ctx} → (kept : Drops.Thin Γ Γ') →
    ∀ {ty : Ty} (v : Var Γ' ty) (point : (environment Γ).Carrier),
      Space.Types.lookup (dropThinToRenaming kept v) point =
        Space.Types.lookup v (dropThinEnv kept point)
  | _, _, .refl _, _, _, _ => rfl
  | _, _, .keep _ _ _ _, _, .head, _ => rfl
  | _, _, .keep _ _ _ kept, _, .tail v, point => dropThin_lookup_env kept v point.2
  | _, _, .drop _ _ _ kept, _, v, point => dropThin_lookup_env kept v point.2

private theorem dropThin_rename_back : {Γ Γ' : Ctx} → (kept : Drops.Thin Γ Γ') →
    ∀ {ty : Ty} (v : Var Γ ty) (v' : Var Γ' ty),
      kept.rename v = some v' → dropThinToRenaming kept v' = v
  | _, _, .refl _, _, _, _, h => by cases h; rfl
  | _, _, .keep _ _ _ _, _, .head, _, h => by cases h; rfl
  | _, _, .keep _ _ _ kept, _, .tail v, v', h => by
      rw [Drops.Thin.rename_keep_tail] at h
      cases hv : kept.rename v with
      | none => simp [hv] at h
      | some w =>
          simp [hv] at h
          subst h
          exact congrArg Var.tail (dropThin_rename_back kept v w hv)
  | _, _, .drop _ _ _ _, _, .head, _, h => by cases h
  | _, _, .drop _ _ _ kept, _, .tail v, v', h =>
      congrArg Var.tail (dropThin_rename_back kept v v' h)

def Reads.select {Δ L : Ctx} : {Γ Γ' : Ctx} → Drops.Thin Γ Γ' → Reads Δ L Γ → Reads Δ L Γ'
  | _, _, .refl _, reads => reads
  | _, _, .keep _ _ _ kept, reads => .cons reads.head (Reads.select kept reads.tail)
  | _, _, .drop _ _ _ kept, reads => Reads.select kept reads.tail

private theorem reads_safe_head {Δ L : Ctx} {A : Ty} : {Γ : Ctx} → (reads : Reads Δ L (A :: Γ)) →
    reads.Defined → Safe reads.head Measure.Set.univ
  | _, .cons _ _, safe => safe.1
  | _, .same _, _ => Safe.var _

private theorem reads_safe_tail {Δ L : Ctx} {A : Ty} : {Γ : Ctx} → (reads : Reads Δ L (A :: Γ)) →
    reads.Defined → reads.tail.Defined
  | _, .cons _ _, safe => safe.2
  | _, .same _, _ => trivial

private theorem reads_select_defined {Δ L : Ctx} : {Γ Γ' : Ctx} → (kept : Drops.Thin Γ Γ') →
    (reads : Reads Δ L Γ) → reads.Defined → (Reads.select kept reads).Defined
  | _, _, .refl _, _, safe => safe
  | _, _, .keep _ _ _ kept, reads, safe =>
      ⟨reads_safe_head reads safe, reads_select_defined kept reads.tail (reads_safe_tail reads safe)⟩
  | _, _, .drop _ _ _ kept, reads, safe =>
      reads_select_defined kept reads.tail (reads_safe_tail reads safe)

private theorem suffixTail_env_apply {A : Ty} : {Γ Γ' : Ctx} → (ending : Suffix (A :: Γ) Γ') →
    (point : (environment Γ').Carrier) → (suffixTail ending).env point = (ending.env point).2
  | _, _, .refl, _ => rfl
  | _, _, .cons ending, point => suffixTail_env_apply ending point.2

private theorem reads_env_head_apply {Δ L : Ctx} {A : Ty} : {Γ : Ctx} →
    (reads : Reads Δ L (A :: Γ)) → (safe : reads.Defined) →
    (headSafe : Safe reads.head Measure.Set.univ) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    Safe.Meaning.meaning reads.head headSafe (joinOf (Γ₀ := Δ) L (latent, residual)) =
      (reads.env safe (latent, residual)).1
  | _, .cons _ _, _, _, _, _ => rfl
  | _, .same ending, _, _, latent, residual =>
      (Safe.Values.var_apply _ _ _).trans
        ((lookup_inBack L (ending.var .head) _).trans
          ((congrArg (Space.Types.lookup (ending.var .head))
              (RePPL.Ch.Meaning.Space.Append.backOf_joinOf L latent residual)).trans
            (Suffix.lookup_env ending .head residual)))

private theorem reads_env_tail_apply {Δ L : Ctx} {A : Ty} : {Γ : Ctx} →
    (reads : Reads Δ L (A :: Γ)) → (safe : reads.Defined) → (tailSafe : reads.tail.Defined) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    reads.tail.env tailSafe (latent, residual) = (reads.env safe (latent, residual)).2
  | _, .cons _ _, _, _, _, _ => rfl
  | _, .same ending, _, _, _, residual => suffixTail_env_apply ending residual

private theorem reads_select_env {Δ L : Ctx} : {Γ Γ' : Ctx} → (kept : Drops.Thin Γ Γ') →
    (reads : Reads Δ L Γ) → (safe : reads.Defined) → (safe' : (Reads.select kept reads).Defined) →
    (latent : (environment L).Carrier) → (residual : (environment Δ).Carrier) →
    (Reads.select kept reads).env safe' (latent, residual) =
      dropThinEnv kept (reads.env safe (latent, residual))
  | _, _, .refl _, _, _, _, _, _ => rfl
  | _, _, .keep _ _ _ kept, reads, safe, safe', latent, residual =>
      Prod.ext
        (reads_env_head_apply reads safe safe'.1 latent residual)
        ((reads_select_env kept reads.tail (reads_safe_tail reads safe) safe'.2 latent residual).trans
          (congrArg (dropThinEnv kept) (reads_env_tail_apply reads safe (reads_safe_tail reads safe) latent residual)))
  | _, _, .drop _ _ _ kept, reads, safe, safe', latent, residual =>
      (reads_select_env kept reads.tail (reads_safe_tail reads safe) safe' latent residual).trans
        (congrArg (dropThinEnv kept) (reads_env_tail_apply reads safe (reads_safe_tail reads safe) latent residual))

theorem dropThin_var_refl_suffix (Γ : Ctx) :
    ∀ {ty : Ty} (v : Var Γ ty), dropThinToRenaming (Drops.Thin.refl Γ) (Suffix.refl.var v) = Suffix.refl.var v :=
  fun _ => rfl

theorem dropThin_var_keep_suffix {A : Ty} {Γ₀ Γ Γ' : Ctx}
    (kept : Drops.Thin Γ Γ') {sourceBase' : Suffix Γ₀ Γ'} {sourceBase : Suffix Γ₀ Γ}
    (ih : ∀ {ty : Ty} (v : Var Γ₀ ty), dropThinToRenaming kept (sourceBase'.var v) = sourceBase.var v) :
    ∀ {ty : Ty} (v : Var Γ₀ ty),
      dropThinToRenaming (Drops.Thin.keep Γ Γ' A kept) ((Suffix.cons sourceBase').var v) =
        (Suffix.cons sourceBase).var v :=
  fun v => congrArg Var.tail (ih v)

theorem dropThin_var_drop_suffix {A : Ty} {Γ₀ Γ Γ' : Ctx}
    (kept : Drops.Thin Γ Γ') {sourceBase' : Suffix Γ₀ Γ'} {sourceBase : Suffix Γ₀ Γ}
    (ih : ∀ {ty : Ty} (v : Var Γ₀ ty), dropThinToRenaming kept (sourceBase'.var v) = sourceBase.var v) :
    ∀ {ty : Ty} (v : Var Γ₀ ty),
      dropThinToRenaming (Drops.Thin.drop Γ Γ' A kept) (sourceBase'.var v) =
        (Suffix.cons sourceBase).var v :=
  fun v => congrArg Var.tail (ih v)

/-- Thin unused source variables from the current frame along `thin : Drops.Thin Γ Γ'`
using a structural `Drops` certificate (no kernel renaming evaluation). -/
theorem J.thinSource {Γ Γ' Γ₀ Δ Δ₀ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {sourceBase' : Suffix Γ₀ Γ'}
    {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ} (thin : Drops.Thin Γ Γ')
    (suffixEq : ∀ {ty : Ty} (v : Var Γ₀ ty), dropThinToRenaming thin (sourceBase'.var v) = sourceBase.var v)
    {M : Code Γ g A} {M₀ : Code Γ' g A}
    (drops : Drops Γ Γ' thin (.code g A) M M₀)
    {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (inner : J sourceBase' residualBase ⟨b.latents, b.cells, Reads.select thin b.reads⟩ M₀ R after) :
    J sourceBase residualBase b M R after := by
  have same : M₀.rename (dropThinToRenaming thin) = M :=
    PartialRenaming.rename_of_renameOption M thin.rename (dropThinToRenaming thin)
      (fun v v' hv => dropThin_rename_back thin v v' hv) (Drops.sound drops)
  subst same
  refine Exchange.J.exchange (fun safe => ?_) inner
  have safe₀ : Frame.Defined ⟨b.latents, b.cells, Reads.select thin b.reads⟩ :=
    ⟨safe.cells, reads_select_defined thin b.reads safe.reads⟩
  refine ⟨safe₀, fun statementSafe => ⟨Safe.rename M₀ (dropThinToRenaming thin) statementSafe, fun residual => ?_⟩⟩
  have hBase : ∀ input : (environment Γ).Carrier,
      sourceBase.env input = sourceBase'.env (dropThinEnv thin input) := fun input =>
    RePPL.Ch.Meaning.Space.Append.environment_ext fun {ty} v =>
      (Suffix.lookup_env sourceBase v input).symm.trans
        ((congrArg (fun u : Var Γ ty => (Space.Types.lookup u).apply input) (suffixEq v).symm).trans
          ((dropThin_lookup_env thin (sourceBase'.var v) input).trans
            (Suffix.lookup_env sourceBase' v (dropThinEnv thin input))))
  have hKept : ∀ input : (environment Γ).Carrier,
      kept (M₀.rename (dropThinToRenaming thin)) (Safe.rename M₀ (dropThinToRenaming thin) statementSafe)
          (Space.productMap (Hom.identity (space A)) sourceBase.env) input =
        kept M₀ statementSafe (Space.productMap (Hom.identity (space A)) sourceBase'.env)
          (dropThinEnv thin input) := fun input => by
    have hRenEnv : Space.Renaming.renameEnvironment (dropThinToRenaming thin) input = dropThinEnv thin input :=
      RePPL.Ch.Meaning.Space.Append.environment_ext fun v =>
        (Space.Traversal.lookup_assemble _ v input).trans (dropThin_lookup_env thin v input)
    rw [kept_apply, kept_apply, law_rename M₀ (dropThinToRenaming thin) statementSafe _ input, hRenEnv]
    refine SFinite.bind_congr rfl fun a => ?_
    exact congrArg (SFinite.pure _) (Prod.ext rfl (hBase input))
  have hEntry : SFinite.map (dropThinEnv thin) ((b.drawn safe).entry residual) =
      ((⟨b.latents, b.cells, Reads.select thin b.reads⟩ : Frame Δ Γ').drawn safe₀).entry residual :=
    (Drawn.entry_map (b.drawn safe)
      ((⟨b.latents, b.cells, Reads.select thin b.reads⟩ : Frame Δ Γ').drawn safe₀)
      (Hom.identity _) (dropThinEnv thin) residual residual (SFinite.bind_unit _).symm fun latent =>
        reads_select_env thin b.reads safe.reads safe₀.reads latent residual).symm
  rw [← hEntry, SFinite.bind_map]
  exact SFinite.bind_congr rfl fun input => hKept input

/-- Materialize `newestFit keep (keep + turn)` into a residual `let`-binding,
shrinking a root network cell from `keep + turn` nodes down to `keep` nodes
mid-program (for instance before observation absorption). -/
theorem J.letNewest {Γ Γ₀ Δ Δ₀ L : Ctx} {A B : Ty} {g h : Grade}
    (keep turn : Nat) {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {rest : Cells Δ L} {reads reads' : Reads Δ (Nodes :: L) Γ}
    (stepped : Stepped (dropAt turn) reads reads')
    {M : Code Γ g A} {R : Code (Rows :: Δ) h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (inner : J sourceBase (.cons residualBase)
      ⟨Nodes :: L, .cons (Cell.root (fitDraws keep) (.var .head)) (rest.weaken Rows),
        reads'.weaken Rows⟩ M R after) :
    J sourceBase residualBase
      ⟨Nodes :: L, .cons (Cell.root (fitDraws (keep + turn)) place) rest, reads⟩ M
      (Code.bind (Code.ret ((newestFit keep (keep + turn)).subst (onto place))) R) after := by
  let pruned : Val Δ Rows := (newestFit keep (keep + turn)).subst (onto place)
  let bMid : Frame Δ Γ := ⟨Nodes :: L, .cons (Cell.root (fitDraws keep) pruned) rest, reads'⟩
  let bNext : Frame (Rows :: Δ) Γ :=
    ⟨Nodes :: L, .cons (Cell.root (fitDraws keep) (.var .head)) (rest.weaken Rows), reads'.weaken Rows⟩
  refine ⟨fun safe => ?_⟩
  obtain ⟨midSafe, hSame⟩ := same_of_newest_root keep turn stepped safe
  have midPlaceSafe : Safe pruned Measure.Set.univ := midSafe.cells.1
  have midStatSafe : Safe (.var .head : Val (Rows :: L) Rows) Measure.Set.univ := midSafe.cells.2.1
  have midRestSafe : rest.Defined := midSafe.cells.2.2
  have nextPlaceSafe : Safe (.var .head : Val (Rows :: Δ) Rows) Measure.Set.univ := Safe.var _
  have nextStatSafe : Safe (.var .head : Val (Rows :: L) Rows) Measure.Set.univ := Safe.var _
  have nextRestSafe : (rest.weaken Rows).Defined := rest.safe_weaken Rows midRestSafe
  have nextSafe : bNext.Defined :=
    ⟨⟨nextPlaceSafe, nextStatSafe, nextRestSafe⟩, Reads.safe_rename _ _ reads' midSafe.reads⟩
  obtain ⟨afterSafe, marg⟩ := inner.holds nextSafe
  have hLift : ∀ residual : (environment Δ).Carrier,
      (bMid.drawn midSafe).entry residual =
        (bNext.drawn nextSafe).entry (Safe.Meaning.meaning pruned midPlaceSafe residual, residual) := fun residual => by
    let val : (space Rows).Carrier := Safe.Meaning.meaning pruned midPlaceSafe residual
    have hCells : bMid.cells.law midSafe.cells residual =
        bNext.cells.law nextSafe.cells (val, residual) := by
      change SFinite.bindContext (rest.law midRestSafe) _ residual =
        SFinite.bindContext ((rest.weaken Rows).law nextRestSafe) _ (val, residual)
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply,
        Cells.law_weaken Rows rest midRestSafe nextRestSafe val residual]
      refine SFinite.bind_congr rfl fun latent => ?_
      change SFinite.bindContext ((Cell.root (fitDraws keep) pruned).kernel midPlaceSafe midStatSafe) _ (residual, latent) =
        SFinite.bindContext ((Cell.root (fitDraws keep) (.var .head)).kernel nextPlaceSafe nextStatSafe) _ ((val, residual), latent)
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
      refine SFinite.bind_congr ?_ fun _ => rfl
      rw [Cell.kernel_root (fitDraws keep) pruned midPlaceSafe midStatSafe residual latent,
        Cell.kernel_root (fitDraws keep) (.var .head) nextPlaceSafe nextStatSafe (val, residual) latent]
      exact congrArg (fitDraws keep).drawLaw
        (Safe.Values.var_apply (.head : Var (Rows :: Δ) Rows) nextPlaceSafe (val, residual)).symm
    exact (SFinite.bind_unit _).symm.trans
      (Drawn.entry_map (bMid.drawn midSafe) (bNext.drawn nextSafe) (Hom.identity _)
        (Hom.identity _) residual (val, residual)
        (hCells.symm.trans (SFinite.bind_unit _).symm) fun latent =>
          Reads.env_weaken Rows reads' midSafe.reads nextSafe.reads latent val residual).symm
  refine ⟨afterSafe, marg.sourceSafe, Safe.bind (Safe.ret midPlaceSafe) marg.residualSafe,
    fun residual _ => ?_, fun _ _ _ _ _ h => SFinite.bind_congr rfl fun p => h p trivial⟩
  have hEntry := (hSame residual).trans (hLift residual)
  have hComm := marg.commutes (Safe.Meaning.meaning pruned midPlaceSafe residual, residual) trivial
  change SFinite.bind _ _ = SFinite.bind _ _ at hComm ⊢
  rw [hEntry, hComm]
  unfold keepAll
  rw [kept_apply, kept_apply,
    law_bind (Code.ret pruned) R (Safe.bind (Safe.ret midPlaceSafe) marg.residualSafe)
      (Safe.ret midPlaceSafe) marg.residualSafe residual,
    law_ret pruned (Safe.ret midPlaceSafe) midPlaceSafe residual, SFinite.pure_bind,
    SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun b => ?_
  change SFinite.bind (SFinite.pure (environment (B :: Rows :: Δ))
      (b, Safe.Meaning.meaning pruned midPlaceSafe residual, residual)) _ =
    SFinite.bind (SFinite.pure (environment (B :: Δ)) (b, residual)) _
  rw [SFinite.pure_bind, SFinite.pure_bind]
  rfl

end RePPL.Inference.Marginal.Network
