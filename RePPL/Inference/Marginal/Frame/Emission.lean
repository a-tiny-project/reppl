module

import RePPL.Ch.Surface
public import RePPL.Inference.Marginal.Frame.Alike
public import RePPL.Inference.Marginal.Frame.CallFacts
public import RePPL.Inference.Marginal.CellTable
import RePPL.Ch.Syntax.EvalSimp
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Reading

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Emission

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.CellCode (TableStat)

variable {stat V obs θ A key : Ty}

/-- **An emission.** A child drawn from a latent of the family `F` through
`F`'s likelihood: `kernel` draws the child at the latent and a parameter, `row`
is the observation the child makes of the latent, `summary` is the statistic
of the child's own marginal `root`. `Emission.chain` is the chain it gives
`J.extend`, whose conditional is `F`'s draw at the statistic moved by the row,
and `Emission.flips` proves the chain's flip from `F.Absorbs` and
`Emission.Lawful`. -/
structure Emission (F : CellFamily stat V obs) (θ A : Ty) where
  rootStat : Ty
  root : DrawFamily rootStat A
  kernel : Code [V, θ] .prob A
  summary : Val [stat, θ] rootStat
  row : Val [A, θ] obs
  kernelSafe : Safe kernel Measure.Set.univ
  summarySafe : Safe summary Measure.Set.univ
  rowSafe : Safe row Measure.Set.univ

namespace Emission

variable {Γ Δ L : Ctx}
variable {F : CellFamily stat V obs} (e : Emission F θ A)

def drawn : Substitution [A, θ] [.product (.product stat θ) A] :=
  two (.projectSecond (.var .head)) (.projectSecond (.projectFirst (.var .head)))

theorem drawn_images : ∀ {ty : Ty} (boundVar : Var [A, θ] ty),
    Safe (drawn (stat := stat) boundVar) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectSecond (Safe.projectFirst (Safe.var _))

def given : Substitution [stat, obs] [.product (.product stat θ) A] :=
  two (.projectFirst (.projectFirst (.var .head))) (e.row.subst drawn)

theorem given_images : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
    Safe (e.given boundVar) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.projectFirst (Safe.var _))
  | _, .tail .head => Safe.subst _ _ drawn_images e.rowSafe

/-- The parent's statistic after the child's row, read at the conditional's place. -/
abbrev moved : Val [.product (.product stat θ) A] stat :=
  ch% given ⊢ F.move (e.row given.1.2 given.2) given.1.1

theorem moved_safe : Safe e.moved Measure.Set.univ := Safe.subst _ _ e.given_images F.moveSafe

/-- The chain of an emission. Its conditional statistic is the parent's
statistic and the parameter, and its conditional is the family's draw at the
statistic moved by the child's row. -/
noncomputable def chain : Chain F.toDrawFamily θ A where
  rootStat := e.rootStat
  condStat := .product stat θ
  root := e.root
  cond := ⟨ch% F.draw e.moved, F.toDrawFamily.call_safe _ e.moved_safe⟩
  kernel := e.kernel
  extend := ch% parameter, statistic ⊢ (e.summary, (statistic, parameter))
  kernelSafe := e.kernelSafe
  extendSafe := Safe.pair e.summarySafe (Safe.pair (Safe.var _) (Safe.var _))

variable (keyType : Key key)
  (valueEvidence : Ch.Syntax.FirstOrder V)

def entryAt : Substitution [V, θ] [.arrow key V, .product key θ] :=
  two (.app (.var .head) (.projectFirst (.var (.tail .head)))) (.projectSecond (.var (.tail .head)))

theorem entryAt_images : ∀ {ty : Ty} (boundVar : Var [V, θ] ty),
    Safe (entryAt (key := key) boundVar) Measure.Set.univ
  | _, .head => Safe.app (Safe.var _) (Safe.projectFirst (Safe.var _))
  | _, .tail .head => Safe.projectSecond (Safe.var _)

def heldAt : Substitution [V, θ] [.product V θ, .sum e.rootStat (.product V θ)] :=
  two (.projectFirst (.var .head)) (.projectSecond (.var .head))

theorem heldAt_images : ∀ {ty : Ty} (boundVar : Var [V, θ] ty),
    Safe (e.heldAt boundVar) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.projectSecond (Safe.var _)

def keyed {S : Ty} : Substitution [S, θ] [S, .product key θ] :=
  two (.var .head) (.projectSecond (.var (.tail .head)))

theorem keyed_images {S : Ty} : ∀ {ty : Ty} (boundVar : Var [S, θ] ty),
    Safe (keyed (key := key) boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.projectSecond (Safe.var _)

def keyedCell {S T : Ty} : Substitution [S, θ] [S, T, .product key θ] :=
  two (.var .head) (.projectSecond (.var (.tail (.tail .head))))

theorem keyedCell_images {S T : Ty} : ∀ {ty : Ty} (boundVar : Var [S, θ] ty),
    Safe (keyedCell (key := key) (T := T) boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.projectSecond (Safe.var _)

abbrev atRoot : Substitution [e.rootStat] [e.rootStat, .sum e.rootStat (.product V θ)] :=
  (Assignment.cons (.var .head) .nil).substitution

abbrev tableRoot : Code [.sum e.rootStat (.product V θ)] .prob A :=
  ch% cell ⊢
    match cell with
    | inl statistic => e.root.draw statistic
    | inr held => e.kernel held.2 held.1

theorem tableRoot_safe : Safe e.tableRoot Measure.Set.univ :=
  Safe.sumCases (Safe.var _)
    (Safe.safe_restrict _ (fun _ _ => trivial) (e.root.call_safe e.atRoot (Safe.var _)))
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.subst _ _ e.heldAt_images e.kernelSafe))

abbrev tableSummary : Val [TableStat key stat V, .product key θ] (.sum e.rootStat (.product V θ)) :=
  ch% entry, table ⊢
    match CellFamily.tableRead keyType table entry.1 with
    | inl statistic => inl (e.summary entry.2 statistic)
    | inr held => inr (held, entry.2)

theorem tableSummary_safe : Safe (e.tableSummary keyType) Measure.Set.univ :=
  Safe.valueSumCases (CellFamily.tableRead_safe keyType (Safe.var _) (Safe.projectFirst (Safe.var _)))
    (Safe.inl (Safe.subst _ _ keyedCell_images e.summarySafe))
    (Safe.inr (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))

/-- **An emission from a table entry.** The child is drawn through the entry
at a key, which joins the parameter. The root is the emission's own root while
the entry holds a statistic, and the kernel at the held value once the entry
is forced. -/
noncomputable def table : Emission (F.table keyType valueEvidence) (.product key θ) A where
  rootStat := .sum e.rootStat (.product V θ)
  root := ⟨e.tableRoot, e.tableRoot_safe⟩
  kernel := ch% entry, values ⊢ e.kernel entry.2 (values entry.1)
  summary := e.tableSummary keyType
  row := ch% entry, value ⊢ (entry.1, e.row entry.2 value)
  kernelSafe := Safe.subst _ _ entryAt_images e.kernelSafe
  summarySafe := e.tableSummary_safe keyType
  rowSafe := Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.subst _ _ keyed_images e.rowSafe)

theorem cond_law (given : (space (.product (.product stat θ) A)).Carrier) :
    e.chain.cond.drawLaw given =
      F.drawLaw (Safe.Meaning.meaning e.moved e.moved_safe (given, ())) :=
  F.toDrawFamily.law_call _ (fun | .head => e.moved_safe) e.chain.cond.drawSafe (given, ())

/-- **The conditional is a root.** A cell rooted at the chain's conditional
draws as a cell rooted at the family at the moved statistic, which is the form
`absorb_entry` and `force_cell` read. -/
theorem rooted (place : Val Δ (.product e.chain.condStat A)) :
    Cell.Alike (Cell.root e.chain.cond place : Cell Δ L V)
      (Cell.root F.toDrawFamily (e.moved.subst fun | .head => place)) where
  place placeSafe := Safe.subst _ _ (fun | .head => placeSafe) e.moved_safe
  statistic _ _ := Safe.var _
  kernels placeSafe statisticSafe placeSafe' statisticSafe' point := by
    obtain ⟨residual, latent⟩ := point
    refine (Cell.kernel_root _ _ placeSafe' statisticSafe' residual latent).trans
      (Eq.trans ?_ (Cell.kernel_root _ _ placeSafe statisticSafe residual latent).symm)
    refine Eq.trans ?_ (e.cond_law _).symm
    exact congrArg F.drawLaw (Safe.Meaning.subst_at e.moved e.moved_safe _
      (fun | .head => placeSafe) placeSafe' residual _ fun | .head => rfl)

noncomputable def rowAt (parameter : (space θ).Carrier) : Hom (space A) (space obs) :=
  Hom.comp (Safe.Meaning.meaning e.row e.rowSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment [θ]) (parameter, ())))

noncomputable def summaryAt (statistic : (space stat).Carrier) (parameter : (space θ).Carrier) :
    (space e.rootStat).Carrier :=
  Safe.Meaning.meaning e.summary e.summarySafe (statistic, parameter, ())

/-- **An emission's premise.** Against a base law of the child, the kernel is
the base reweighted by the family's likelihood of the child's row, and the
base reweighted by the predictive weight of that row is a factor times the
root at the summary. -/
structure Lawful (base : (space θ).Carrier → SFinite.Law (space A))
    (factor : (space stat).Carrier → (space θ).Carrier → Real.ENNReal) : Prop where
  kernelReads : ∀ parameter, e.chain.kernelAt parameter =
    observeBy (base parameter) (Hom.comp F.likelihoodJoint
      (Space.pair (Space.first _ _) (Hom.comp (e.rowAt parameter) (Space.second _ _))))
  rootReads : ∀ statistic parameter,
    SFinite.weight (Hom.comp (F.evidenceAt statistic) (e.rowAt parameter)) (base parameter) =
      SFinite.scale _ (factor statistic parameter, e.root.drawLaw (e.summaryAt statistic parameter))

theorem extendAt_eq (statistic : (space stat).Carrier) (parameter : (space θ).Carrier) :
    e.chain.extendAt statistic parameter = (e.summaryAt statistic parameter, (statistic, parameter)) :=
  (Safe.Rules.pair_apply _ _ _ e.summarySafe (Safe.pair (Safe.var _) (Safe.var _)) _).trans
    (congrArg (Prod.mk _) (by read_meaning))

theorem moved_apply (statistic : (space stat).Carrier) (parameter : (space θ).Carrier)
    (child : (space A).Carrier) :
    Safe.Meaning.meaning e.moved e.moved_safe (((statistic, parameter), child), ()) =
      F.moveAt (e.rowAt parameter child) statistic :=
  Safe.Meaning.subst_at F.move F.moveSafe e.given e.given_images e.moved_safe _
    (statistic, e.rowAt parameter child, ()) fun
    | .head => by simp only [given, two]; read_meaning
    | .tail .head => Safe.Meaning.subst_at e.row e.rowSafe drawn drawn_images _ _
        (child, parameter, ()) fun
        | .head => by simp only [drawn, two]; read_meaning
        | .tail .head => by simp only [drawn, two]; read_meaning

/-- **The flip of an emission.** A lawful emission of a family that absorbs
its likelihood flips: drawing the latent and then the child is drawing the
child from the root and then the latent at the moved statistic. -/
theorem flips {base : (space θ).Carrier → SFinite.Law (space A)}
    {factor : (space stat).Carrier → (space θ).Carrier → Real.ENNReal}
    (lawful : e.Lawful base factor) (absorbs : F.Absorbs) : e.chain.Flips := fun statistic parameter =>
  Chain.flips_of_absorbs F e.chain absorbs statistic parameter (base parameter) (e.rowAt parameter)
    (factor statistic parameter) (lawful.kernelReads parameter)
    ((lawful.rootReads statistic parameter).trans (by rw [extendAt_eq]; rfl))
    (by
      rw [extendAt_eq]
      exact Hom.ext fun child => (e.cond_law _).trans
        (congrArg F.drawLaw (e.moved_apply statistic parameter child)))

theorem table_rowAt (parameter : (space (.product key θ)).Carrier) (child : (space A).Carrier) :
    (e.table keyType valueEvidence).rowAt parameter child =
      (parameter.1, e.rowAt parameter.2 child) :=
  (Safe.Rules.pair_apply _ _ _ (Safe.projectFirst (Safe.var _))
    (Safe.subst _ _ keyed_images e.rowSafe) _).trans
    (congr (congrArg Prod.mk (by read_meaning))
      (Safe.Meaning.subst_at e.row e.rowSafe keyed keyed_images _ _
        (child, parameter.2, ()) fun
        | .head => by simp only [keyed, two]; read_meaning
        | .tail .head => by simp only [keyed, two]; read_meaning))

theorem table_kernelAt (parameter : (space (.product key θ)).Carrier)
    (table : (space (.arrow key V)).Carrier) :
    (e.table keyType valueEvidence).chain.kernelAt parameter table =
      e.chain.kernelAt parameter.2 (table parameter.1) := by
  rw [Chain.kernelAt_apply, Chain.kernelAt_apply]
  exact congrArg (Space.Monad.Laws.embed .prob _)
    (Safe.Meaning.subst_at e.kernel e.kernelSafe entryAt entryAt_images _ _
      (table parameter.1, parameter.2, ()) fun
      | .head => by simp only [entryAt, two]; read_meaning
      | .tail .head => by simp only [entryAt, two]; read_meaning)

theorem tableRoot_apply (point : (space (.sum e.rootStat (.product V θ))).Carrier) :
    Safe.Meaning.meaning e.tableRoot e.tableRoot_safe (point, ()) =
      match point with
      | .inl root => Safe.Meaning.meaning (e.root.draw.subst e.atRoot)
          (e.root.call_safe e.atRoot (Safe.var _))
          ((root, point, ()) : (environment [e.rootStat, .sum e.rootStat (.product V θ)]).Carrier)
      | .inr held => Safe.Meaning.meaning (e.kernel.subst e.heldAt)
          (Safe.subst _ _ e.heldAt_images e.kernelSafe)
          ((held, point, ()) : (environment [.product V θ, .sum e.rootStat (.product V θ)]).Carrier) := by
  refine (Safe.Meaning.sumCases_everywhere (.var .head) _ _ e.tableRoot_safe (Safe.var _)
    (e.root.call_safe e.atRoot (Safe.var _)) (Safe.subst _ _ e.heldAt_images e.kernelSafe) _).trans ?_
  rw [Space.Operations.sumCases_apply, Safe.Values.var_apply]
  cases point <;> rfl

theorem tableRoot_inl (root : (space e.rootStat).Carrier) :
    (e.table keyType valueEvidence).root.drawLaw (Sum.inl root) = e.root.drawLaw root := by
  refine congrArg (Space.Monad.Laws.embed .prob _) ((e.tableRoot_apply (Sum.inl root)).trans ?_)
  exact (e.root.draw_subst e.atRoot (fun | .head => Safe.var _) _ _).trans
    (congrArg (fun point => Safe.Meaning.meaning e.root.draw e.root.drawSafe (point, ()))
      (Safe.Values.var_apply Var.head (Safe.var _) _))

theorem tableRoot_inr (held : (space V).Carrier) (parameter : (space θ).Carrier) :
    (e.table keyType valueEvidence).root.drawLaw (Sum.inr (held, parameter)) =
      e.chain.kernelAt parameter held :=
  (congrArg (Space.Monad.Laws.embed .prob _) ((e.tableRoot_apply (Sum.inr (held, parameter))).trans
    (Safe.Meaning.subst_at e.kernel e.kernelSafe e.heldAt e.heldAt_images _ _
      (held, parameter, ()) fun
      | .head => by simp only [heldAt, two]; read_meaning
      | .tail .head => by simp only [heldAt, two]; read_meaning))).trans
    (e.chain.kernelAt_apply parameter held).symm

variable [DecidableEq (space key).Carrier]

theorem table_summaryAt (statistic : (space (TableStat key stat V)).Carrier)
    (parameter : (space (.product key θ)).Carrier) :
    (e.table keyType valueEvidence).summaryAt statistic parameter =
      match CellFamily.tableCell keyType statistic parameter.1 with
      | .inl inner => Sum.inl (e.summaryAt inner parameter.2)
      | .inr held => Sum.inr (held, parameter.2) := by
  refine (Safe.Values.valueSumCases_apply _ _ _ (e.tableSummary_safe keyType)
      (CellFamily.tableRead_safe keyType (Safe.var _) (Safe.projectFirst (Safe.var _)))
      (Safe.inl (Safe.subst _ _ keyedCell_images e.summarySafe))
      (Safe.inr (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))) _).trans
    ((Space.Operations.sumCases_apply _ _ _ _).trans ?_)
  rw [CellFamily.tableRead_apply keyType _ _ (Safe.var _) (Safe.projectFirst (Safe.var _))]
  rw [Safe.Values.var_apply, Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]
  show (match CellFamily.tableCell keyType statistic parameter.1 with
    | .inl value => _
    | .inr value => _) = _
  generalize CellFamily.tableCell keyType statistic parameter.1 = cell
  cases cell with
  | inl inner =>
      exact (Safe.Rules.inl_apply _ _ (Safe.subst _ _ keyedCell_images e.summarySafe) _).trans
        (congrArg Sum.inl (Safe.Meaning.subst_at e.summary e.summarySafe keyedCell keyedCell_images
          _ _ (inner, parameter.2, ()) fun
          | .head => by simp only [keyedCell, two]; read_meaning
          | .tail .head => by simp only [keyedCell, two]; read_meaning))
  | inr held =>
      exact (Safe.Rules.inr_apply _ _ (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))) _).trans
        (congrArg Sum.inr (by read_meaning))

variable {e} in
/-- A lawful emission is lawful through a table entry, with the factor read at
the entry's statistic. -/
theorem Lawful.table {base : (space θ).Carrier → SFinite.Law (space A)}
    {factor : (space stat).Carrier → (space θ).Carrier → Real.ENNReal}
    (lawful : e.Lawful base factor) :
    (e.table keyType valueEvidence).Lawful (fun parameter => base parameter.2)
      (fun statistic parameter =>
        match CellFamily.tableCell keyType statistic parameter.1 with
        | .inl inner => factor inner parameter.2
        | .inr _ => Real.ENNReal.one) where
  kernelReads parameter := Hom.ext fun table => by
    refine (e.table_kernelAt keyType valueEvidence parameter table).trans ?_
    rw [lawful.kernelReads, observeBy_apply, observeBy_apply]
    refine congrArg (fun density => SFinite.weight density (base parameter.2)) (Hom.ext fun child => ?_)
    show F.likelihoodAt (e.rowAt parameter.2 child) (table parameter.1) =
      (F.table keyType valueEvidence).likelihoodAt
        ((e.table keyType valueEvidence).rowAt parameter child) table
    rw [table_rowAt, CellFamily.table_likelihoodAt]
    rfl
  rootReads statistic parameter := by
    rw [table_summaryAt]
    have density : Hom.comp ((F.table keyType valueEvidence).evidenceAt statistic)
          ((e.table keyType valueEvidence).rowAt parameter) =
        match CellFamily.tableCell keyType statistic parameter.1 with
        | .inl inner => Hom.comp (F.evidenceAt inner) (e.rowAt parameter.2)
        | .inr held => Hom.comp (Hom.comp F.likelihoodJoint
            (Space.pair (Space.first _ _) (Hom.comp (e.rowAt parameter.2) (Space.second _ _))))
            (Space.pair (Hom.constant _ _ held) (Hom.identity _)) := by
      refine Hom.ext fun child => ?_
      show (F.table keyType valueEvidence).weightAt
        ((e.table keyType valueEvidence).rowAt parameter child) statistic = _
      rw [table_rowAt, CellFamily.table_weightAt, CellFamily.tableGet_apply]
      generalize CellFamily.tableCell keyType statistic parameter.1 = cell
      cases cell <;> rfl
    rw [density]
    generalize CellFamily.tableCell keyType statistic parameter.1 = cell
    cases cell with
    | inl inner =>
        exact (lawful.rootReads inner parameter.2).trans
          (congrArg (fun law => SFinite.scale _ (factor inner parameter.2, law))
            (e.tableRoot_inl keyType valueEvidence _).symm)
    | inr held =>
        refine ((observeBy_apply _ _ held).symm.trans
          (congrFun (congrArg _ (lawful.kernelReads parameter.2).symm) held)).trans ?_
        rw [e.tableRoot_inr keyType valueEvidence]
        exact (SFinite.scale_one _).symm

end Emission

section Entry

open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open RePPL.Inference.Marginal.Frame.Reading (law_of_meaning)

variable {Γ Δ : Ctx}

theorem entry_images {table : Val Γ (.arrow key V)} {at_ : Val Γ key} {parameter : Val Γ θ}
    (tableSafe : Safe table Measure.Set.univ) (keySafe : Safe at_ Measure.Set.univ)
    (parameterSafe : Safe parameter Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [V, θ] ty),
      Safe (two (Phrase.app table at_) parameter boundVar) Measure.Set.univ := fun
  | .head => Safe.app tableSafe keySafe
  | .tail .head => parameterSafe

/-- **A kernel at a table entry chains.** A kernel called at the entry of a
table the frame holds as one latent, and at a parameter the residual reads,
chains as the kernel through the entry at the key and the parameter. -/
theorem chains_entry {b : Frame Δ Γ} {kernel : Code [V, θ] .prob A} {table : Val Γ (.arrow key V)}
    {at_ : Val Γ key} {at' : Val Δ key} {parameter : Val Γ θ} {parameter' : Val Δ θ}
    {index : Var b.latents (.arrow key V)}
    (kernelSafe : Safe kernel Measure.Set.univ)
    (readsKey : b.translate at_ = some at')
    (readsParameter : b.translate parameter = some parameter')
    (readsLatent : PartialRenaming.renameOption (table.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (tableSafe : Safe table Measure.Set.univ := by safe)
    (keySafe : Safe at_ Measure.Set.univ := by safe)
    (parameterSafe : Safe parameter Measure.Set.univ := by safe)
    (keySafe' : Safe at' Measure.Set.univ := by safe)
    (parameterSafe' : Safe parameter' Measure.Set.univ := by safe) :
    ChainsAs b (kernel.subst (two (.app table at_) parameter)) index
      (kernel.subst (Emission.entryAt (key := key))) (.pair at' parameter') where
  sourceSafe := Safe.subst _ _ (entry_images tableSafe keySafe parameterSafe) kernelSafe
  kernelSafe := Safe.subst _ _ Emission.entryAt_images kernelSafe
  parameterSafe := Safe.pair keySafe' parameterSafe'
  chains defined residual point := by
    have readingSafe := Safe.subst table b.reads.subst (b.reads.allSafe defined.reads) tableSafe
    apply law_of_meaning
    refine (Safe.Meaning.subst_at kernel kernelSafe _ (entry_images tableSafe keySafe parameterSafe) _ _
      (Space.Types.lookup index point (Safe.Meaning.meaning at' keySafe' residual),
        Safe.Meaning.meaning parameter' parameterSafe' residual, ()) fun
      | .head => ?_
      | .tail .head => ?_).trans
      (Safe.Meaning.subst_at kernel kernelSafe Emission.entryAt Emission.entryAt_images _ _ _ fun
        | .head => ?_
        | .tail .head => ?_).symm
    · refine (Safe.Values.app_apply table at_ _ tableSafe keySafe _).trans ?_
      rw [b.meaning_reads table tableSafe readingSafe defined point residual,
        reading_lookup readsLatent readingSafe point residual,
        b.meaning_translate readsKey defined keySafe keySafe' point residual]
      rfl
    · exact b.meaning_translate readsParameter defined parameterSafe parameterSafe' point residual
    · simp only [Emission.entryAt, two]; read_meaning
    · simp only [Emission.entryAt, two]; read_meaning

end Entry

end RePPL.Inference.Marginal.Frame.Emission
