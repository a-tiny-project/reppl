module

public import RePPL.Choir.Exact.Law
public import RePPL.Choir.Law.Open
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Exact

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open Probability Probability.QuasiBorel

namespace Context

/-- The source environment obtained by unpacking an exact input tuple. -/
def environment : (first : Ty) → (rest : List Ty) →
    (Space.Types.space (tuple first rest)).Carrier →
      (Space.Types.environment (first :: rest)).Carrier
  | _, [], point => (point, ())
  | _, earlier :: rest, point => (point.2, environment earlier rest point.1)

/-- Every projection used to spread a safe tuple is safe. -/
@[trust_claim] theorem spread_safe {target : Ctx} (first : Ty) (rest : List Ty)
    (value : Val target (tuple first rest)) (safe : Safe value Measure.Set.univ)
    {ty : Ty} (bound : Var (first :: rest) ty) :
    Safe (spread first rest value bound) Measure.Set.univ := by
  induction rest generalizing first ty with
  | nil =>
      cases bound with
      | head => exact safe
      | tail bound => nomatch bound
  | cons earlier rest induction =>
      cases bound with
      | head => exact Safe.projectSecond safe
      | tail bound => exact induction earlier (.projectFirst value) (Safe.projectFirst safe) bound

/-- Spreading a tuple reads each variable from its unpacked environment. -/
@[trust_claim] theorem spread_meaning {target : Ctx} (first : Ty) (rest : List Ty)
    (value : Val target (tuple first rest)) (safe : Safe value Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    {ty : Ty} (bound : Var (first :: rest) ty) :
    Meaning.meaning (spread first rest value bound) (spread_safe first rest value safe bound) input =
      Space.Types.lookup bound (environment first rest (Meaning.meaning value safe input)) := by
  induction rest generalizing first ty with
  | nil =>
      cases bound with
      | head => rfl
      | tail bound => nomatch bound
  | cons earlier rest induction =>
      cases bound with
      | head => exact Rules.projectSecond_apply value _ safe input
      | tail bound =>
          exact (induction earlier (.projectFirst value) (Safe.projectFirst safe) bound).trans
            (congrArg (fun point => Space.Types.lookup bound (environment earlier rest point))
              (Rules.projectFirst_apply value _ safe input))

/-- Collecting a safe source program's parameters into one tuple preserves safety. -/
@[trust_claim] theorem uncurry_safe {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result) (safe : Safe program Measure.Set.univ) :
    Safe (uncurry program) Measure.Set.univ :=
  Safe.subst program _ (fun bound => spread_safe first rest (.var .head) (Safe.var .head) bound) safe

/-- A source program with tupled parameters means the original program at the
unpacked input environment. -/
@[trust_claim] theorem uncurry_meaning {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result) (safe : Safe program Measure.Set.univ)
    (point : (Space.Types.space (tuple first rest)).Carrier) :
    Meaning.meaning (uncurry program) (uncurry_safe program safe) (point, ()) =
      Meaning.meaning program safe (environment first rest point) :=
  Meaning.subst_at program safe
    (spread first rest (.var .head : Val [tuple first rest] (tuple first rest)))
    (fun bound => spread_safe first rest (.var .head) (Safe.var .head) bound) _
    (point, ()) (environment first rest point) fun bound =>
      (spread_meaning first rest (.var .head : Val [tuple first rest] (tuple first rest))
        (Safe.var .head) (point, ()) bound).trans
          (congrArg (fun value => Space.Types.lookup bound (environment first rest value))
            ((Meaning.meaning_apply _ _ _).trans (varOn_apply .head _ _)))

end Context

namespace Law

/-- An exact table represents the source probability meaning when tupled
source code belongs to the direct loop-free fragment, the flat thunk-inlining
fragment, or the supported region-rewriting fragment. The registered fusions
must preserve laws, the source must be safe everywhere, and the closed input
must read to a stored value agreeing with the mathematical tuple. The output
must be ground and table computation must succeed. Each fragment establishes
successful lowering and construction of the module law. The conclusion reads
the original source at the unpacked input, with no normalization of the table.
It does not cover truncated state loops or native numerical execution. -/
@[trust_claim] theorem table?_source_meaning [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {first result : Ty} {rest : List Ty}
    {program : Code (first :: rest) .prob result} {input : Val [] (Context.tuple first rest)}
    {budget : Nat} {stored : Dialect.Value (Context.tuple first rest)}
    {point : (Space.Types.space (Context.tuple first rest)).Carrier}
    {table : Ch.Exact.Table (result.denote Ch.Exact.Core.base)}
    (ground : Semantics.Ground result = true) (read : read? input = some stored)
    (agrees : Choir.Law.Table.Relation.Agrees (Context.tuple first rest) stored point)
    (safe : Safe program Measure.Set.univ)
    (fragment :
      (Context.uncurry program).lowered = true ∨
      (Lower.Thunk.Flat (Context.uncurry program) Lower.Thunk.Known.none true = true ∧
        Lower.Fragment.Lowerable (Context.uncurry program) = false ∧
        Lower.Fragment.Lowerable (Lower.Thunk.prepare (Context.uncurry program)) = true) ∨
      ∃ rewritten,
        Dialect.Region.rewrite (Context.uncurry program) = some rewritten ∧
        Lower.Fragment.Lowerable (Lower.Thunk.prepare (Context.uncurry program)) = false ∧
        Lower.Fragment.Lowerable (Lower.Thunk.prepare rewritten) = true)
    (found : table? program input budget = some table) :
    Ch.Exact.Representation.embedTable (Choir.Law.Table.Relation.ground_firstOrder result ground)
        table =
      FirstOrder.Values.lawMeasure .prob (Choir.Law.Table.Relation.ground_firstOrder result ground)
        (Meaning.meaning program safe (Context.environment first rest point)) := by
  have sourceSafe := Context.uncurry_safe program safe
  have loweredLaw : ∃ module,
      Lower.lowerWithinAt budget (Context.uncurry program) = some module ∧
      Dialect.Module.lawAt (Context.tuple first rest) result module =
        some (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space result))
          (Meaning.meaning (Context.uncurry program) sourceSafe)) := by
    rcases fragment with direct | ⟨flat, refused, prepared⟩ | ⟨rewritten, rewrite, refused, prepared⟩
    · exact ⟨_, Choir.Law.Open.lowerWithinAt_meaning budget _ direct sourceSafe⟩
    · exact ⟨_, Choir.Law.Open.lowerWithinAt_inline_law (.leaf flat sourceSafe) refused prepared⟩
    · exact ⟨_, Choir.Law.Open.lowerWithinAt_region_meaning budget rewrite sourceSafe refused prepared⟩
  obtain ⟨module, lowered, lawful⟩ := loweredLaw
  have tableLaw := (table?_law ground read agrees lowered lawful found).symm
  change Ch.Exact.Representation.embedTable _ table =
    FirstOrder.Values.lawMeasure .sfin _
      (Space.Monad.Laws.embed .prob (Space.Types.space result)
        (Meaning.meaning (Context.uncurry program) sourceSafe (point, ()))) at tableLaw
  rw [FirstOrder.Values.lawMeasure_embed, Context.uncurry_meaning] at tableLaw
  exact tableLaw

end Law

end RePPL.Choir.Exact
