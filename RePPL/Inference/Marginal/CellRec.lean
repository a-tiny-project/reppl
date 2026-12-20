module

public import RePPL.Inference.Marginal.Family
public import RePPL.Ch.Meaning.Memo.Recursive.Clamped

@[expose] public section

set_option autoImplicit false

/-!
# A recursive table as a draw family

A `mem rec` table partly drawn is a latent of the frame logic. Its statistic is
the store of the entries drawn so far beside the body's parameter, and its
draw is the `memRec` of the body clamped at that store (`RecFamily.table`),
whose law is the residual of the store's clamp (`table_drawLaw`). At the empty
store it is the table.
-/

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Memo.Recursive (Store Masked clampedBody)

/-- The statistic of a recursive table: its store beside the body's parameter. -/
abbrev RecStat (key result param : Ty) : Ty := .product (Store key result) param

/-- A recursive table over a parameter: its keys, rank and closed body. -/
structure RecFamily (key result param rankTy : Ty) where
  keyed : Key key
  output : Ch.Syntax.FirstOrder result
  order : RankType rankTy
  rank : Val [key] rankTy
  rankPure : Pure rank
  body : Code [key, Masked key result, param] .prob result
  bodySafe : Safe body Measure.Set.univ

namespace RecFamily

variable {key result param rankTy : Ty} (B : RecFamily key result param rankTy)

def split : Substitution [Store key result, param] [RecStat key result param]
  | _, .head => .projectFirst (.var .head)
  | _, .tail .head => .projectSecond (.var .head)

theorem split_images : ∀ {ty : Ty} (boundVar : Var [Store key result, param] ty),
    Safe (split boundVar) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.projectSecond (Safe.var _)

abbrev clamped : Code [Store key result, param] .prob (.arrow key result) :=
  .memRec B.keyed B.order B.rank (clampedBody B.keyed B.body)

theorem clamped_safe : Safe B.clamped Measure.Set.univ :=
  Memo.Recursive.clamped_safe B.keyed B.output B.order B.rank B.rankPure B.bodySafe

/-- The table given a store, as a draw: the `memRec` of the body clamped at the store. -/
def table : DrawFamily (RecStat key result param) (.arrow key result) where
  draw := B.clamped.subst split
  drawSafe := Safe.subst _ _ split_images B.clamped_safe

/-- The table's law at a statistic: the residual of its store's clamp. -/
noncomputable def residualAt :
    Hom (space (RecStat key result param)) (Space.Monad.laws .prob (space (.arrow key result))) :=
  Hom.comp (Space.RecursiveMemo.residual B.keyed B.output (B.order.order Carrier.Base.base)
      (fun point => B.rank.evalV Carrier.Base.base (point, ())) (Safe.Meaning.meaning B.body B.bodySafe))
    (Space.pair (Space.pair (Space.second _ _) (Hom.constant _ _ ()))
      (Hom.comp (Memo.Recursive.clamp B.keyed) (Space.first _ _)))

theorem table_meaning (statistic : (space (RecStat key result param)).Carrier) :
    Safe.Meaning.meaning B.table.draw B.table.drawSafe (statistic, ()) = B.residualAt statistic := by
  refine (Safe.Meaning.subst_at B.clamped B.clamped_safe split split_images _ (statistic, ())
    (statistic.1, statistic.2, ()) fun
    | .head => (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
        (congrArg Prod.fst (Safe.Values.var_apply _ _ _))
    | .tail .head => (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
        (congrArg Prod.snd (Safe.Values.var_apply _ _ _))).trans
    (Memo.Recursive.residualAt_eq_memRec B.keyed B.output B.order B.rank B.bodySafe B.clamped_safe
      (statistic.2, ()) statistic.1).symm

theorem table_drawLaw (statistic : (space (RecStat key result param)).Carrier) :
    B.table.drawLaw statistic = Space.Monad.Laws.embed .prob _ (B.residualAt statistic) :=
  congrArg (Space.Monad.Laws.embed .prob _) (B.table_meaning statistic)

end RecFamily

end RePPL.Inference.Marginal
