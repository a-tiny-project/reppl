module
meta import Trust.Claim

public import Examples.Domains.Cognition.Relational.Source
public import RePPL.Distributions.Stick.Rows
import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

/-! # `labels` is safe

`labels` draws a table of sticks keyed by sort and index, then runs the
promoted stick search on each entity's row. The search is safe only on a good
row (`Stick.Support.searchCertificate`), and the table's rows are exhausting,
so good, almost surely (`Stick.Rows.table_rows_exhausting`). So `labels` is safe everywhere, for any
number of sorts and items (`labels_safe`). This is the input the memo
translation's region-relative simulation consumes.
-/

namespace Examples.Domains.Cognition.Relational.Safe

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open RePPL RePPL.Distributions
open Probability Probability.QuasiBorel
open Examples.Domains.Cognition.Relational.Source

abbrev Params (sorts items : Nat) : Ctx := [.tensor [items] (.index [sorts]), .tensor [sorts] (.real .positive)]
abbrev TableTy (sorts : Nat) : Ty := ((Ty.index [sorts]).product .nat).arrow (.real .positive)
abbrev EntityContext (sorts items : Nat) : Ctx := .index [items] :: TableTy sorts :: Params sorts items

/-- An entity's row of the sticks table: the sticks at its sort. -/
def row {sorts items : Nat} : Val (EntityContext sorts items) (.arrow .nat (.real .positive)) :=
  ch% sortOf, sticks, entity ⊢ fun index => sticks (sortOf[entity], index)

def searchArguments {sorts items : Nat} :
    Substitution [.arrow .nat (.real .positive)] (EntityContext sorts items)
  | _, .head => row

theorem searchArguments_admitted {sorts items : Nat} :
    Admitted (searchArguments (sorts := sorts) (items := items)) = true := rfl

abbrev KeyContext (sorts items : Nat) : Ctx := ((Ty.index [sorts]).product .nat) :: Params sorts items

def sticksImages {sorts items : Nat} :
    Substitution [.real .positive, .real .positive] (KeyContext sorts items)
  | _, .head => ch% concentration, _, key ⊢ concentration[key.1]
  | _, .tail .head => ch% 1

@[trust_claim] theorem labels_eq {sorts items : Nat} :
    @labels sorts items =
      Code.bind (Code.mem (.product (.index [sorts]) .nat) (Beta.Code.gammaRatio.subst sticksImages))
        (Code.bind (Code.mem (.index [items])
            (Stick.Support.searchCertificate.code.subst searchArguments))
          (Code.ret ((Val.var (.tail .head)).app (Val.var .head)).tabulate)) := by
  show Code.bind (Code.mem _ (Beta.Code.gammaRatio.subst _)) _ = _
  congr 3
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar => nomatch boundVar

@[trust_claim] theorem sticksImages_safe {sorts items : Nat} :
    ∀ {ty : Ty} (boundVar : Var [.real .positive, .real .positive] ty),
      Safe ((sticksImages (sorts := sorts) (items := items)) boundVar) Measure.Set.univ
  | _, .head => by
      show Safe ((Val.var (.tail (.tail .head))).tensorIndex (Val.var .head).fst :
        Val (KeyContext sorts items) _) _
      safe
  | _, .tail .head => by
      show Safe (Val.literal (LiteralForm.real Domain.positive) ⟨1, by decide⟩ :
        Val (KeyContext sorts items) _) _
      safe

@[trust_claim] theorem sticksBody_safe {sorts items : Nat} :
    Safe (Beta.Code.gammaRatio.subst (sticksImages (sorts := sorts) (items := items)))
      Measure.Set.univ :=
  Safe.subst _ sticksImages sticksImages_safe Beta.Law.gammaRatio_safe

noncomputable def concentrationAt {sorts items : Nat}
    (sort : (atomic (Key.index [sorts]).firstOrder).Carrier)
    (input : (environment (Params sorts items)).Carrier) : Measure.Real.Carrier :=
  (input.2.1.toFun ((ofAtomic (Key.index [sorts]).firstOrder).apply sort)).val

@[trust_claim] theorem sticksBody_law {sorts items : Nat} (input : (environment (Params sorts items)).Carrier)
    (sort : (atomic (Key.index [sorts]).firstOrder).Carrier) (index : Nat) :
    (lawMeasure .prob (.real .positive) (meaning (Beta.Code.gammaRatio.subst sticksImages)
        sticksBody_safe
        (ofAtomic (Key.product (Key.index [sorts]) .nat).firstOrder (sort, index), input))).map
      Gamma.Code.inclusion.function Gamma.Code.inclusion.measurable =
    Measure.Stick.pitmanYorLaws (concentrationAt sort input) Real.Construction.Dedekind.zero index := by
  rw [Stick.Rows.gammaRatio_subst_read sticksImages sticksImages_safe, Stick.Memo.betaValue_real,
    Measure.Stick.pitmanYorLaws_zero]
  congr 1
  · simp (disch := safe) only [sticksImages, meaning_simps]
    exact Probability.Real.Construction.Dedekind.ofRat_one
  · simp (disch := safe) only [sticksImages, meaning_simps]
    rfl

/-- Where every entity's row of the sticks table is good: the search
certificate's region, pulled back along each entity's row. -/
noncomputable def RowsGood {sorts items : Nat} : Region (TableTy sorts :: Params sorts items) :=
  fun input => ∀ entity : (space (.index [items])).Carrier,
    RegionCertificate.pullback Stick.Support.searchCertificate.region searchArguments
      searchArguments_admitted (entity, input)

@[trust_claim] theorem rowsGood_measurable {sorts items : Nat} :
    (environment (TableTy sorts :: Params sorts items)).toMeasurable.Measurable
      (RowsGood (sorts := sorts) (items := items)) :=
  forallKey_measurable (.index [items])
    (RegionCertificate.pullback_measurable Stick.Support.searchCertificate.measurable
      searchArguments searchArguments_admitted)

/-- `labels` is safe everywhere. The sticks table draws `Beta(1, c[sort])` at
each key, so every row is exhausting, so good, almost surely
(`Stick.Rows.table_rows_exhausting`).
Where every entity's row is good, each entity's promoted search is the search
certificate at that row (`RegionCertificate.subst_pullback`), so the bind
lands. -/
@[trust_claim] theorem labels_safe {sorts items : Nat} : Safe (@labels sorts items) Measure.Set.univ := by
  rw [labels_eq]
  refine bind_safe_on _ _ (Safe.mem_firstOrder _ sticksBody_safe (.real .positive)) RowsGood
    (Region.bindRegion_measurable _ rowsGood_measurable) ?_ ?_
  · refine Meaning.bind_safe _ _ (memOn (.index [items]) ?_ ?_) ?_
    · exact safe_restrict _ (fun point good => good point.1)
        (RegionCertificate.subst_pullback _ Stick.Support.searchCertificate.safe searchArguments
          searchArguments_admitted)
    · exact Space.Memo.MemoResult.firstOrder (.index [items]) .nat
    · exact safe_restrict _ (fun _ _ => trivial) (by safe)
  · intro point
    refine enters_of_ae _ _ point ?_
    rw [meaningOn_eq_meaning _ (Safe.mem_firstOrder _ sticksBody_safe (.real .positive))]
    refine (Stick.Rows.table_rows_exhausting (.index [sorts]) _ sticksBody_safe concentrationAt
      (fun _ _ => Real.Construction.Dedekind.zero)
      (fun _ _ => Real.Construction.Dedekind.le_refl _)
      (fun _ _ => Real.Construction.Dedekind.one_positive)
      (fun sort input => by
        rw [Real.Construction.Dedekind.neg_zero]
        exact (input.2.1.toFun ((ofAtomic (Key.index [sorts]).firstOrder).apply sort)).property)
      (fun sort index input => sticksBody_law input sort index) point.val).mono
      fun table good entity => ?_
    have rowSafe : Safe (row : Val (EntityContext sorts items) _) Measure.Set.univ := by
      unfold row
      safe
    refine (RegionCertificate.pullback_at searchArguments searchArguments_admitted _
      (meaning row rowSafe (entity, (table, point.val)), ()) fun boundVar _ => ?_).mpr ?_
    · cases boundVar with
      | head => rfl
      | tail boundVar => nomatch boundVar
    · have sorted := good ((toAtomic (Key.index [sorts]).firstOrder).apply (point.val.1.toFun entity))
      have rowEq : Stick.Support.rawTable (meaning row rowSafe (entity, (table, point.val)), ()) =
          fun index => Stick.Rows.tableRaw (.index [sorts]) table
            ((toAtomic (Key.index [sorts]).firstOrder).apply (point.val.1.toFun entity), index) := by
        funext index
        unfold Stick.Support.rawTable Stick.Rows.tableRaw
        unfold row at rowSafe ⊢
        simp (disch := safe) only [meaning_simps]
        rfl
      exact Stick.Rows.goodSticks_of_exhausting _ (rowEq ▸ sorted)

end Examples.Domains.Cognition.Relational.Safe
