module
meta import Trust.Claim

public import RePPL.Distributions.Stick.Memo
public import Probability.Measure.Stick.Rows

@[expose] public section

set_option autoImplicit false

/-!
# A memo table of sticks by sort

`labels` (Relational.Source) draws one table of sticks keyed by a sort and an
index, `mem (key : Fin [sorts] × ℕ) ↦ gammaRatio 1 concentration[key.1]`, and
searches each sort's row. The search is safe only on a good row
(`Stick.Support.searchCertificate`). This file gives the table's side: the
table is the product of its body's laws at the keys (`table_product`), so when
the body draws Pitman-Yor sticks at each sort's parameters every row is
exhausting almost surely (`table_rows_exhausting`): its sticks lie in `[0, 1)`
and its weights sum to one. An exhausting row is good
(`goodSticks_of_exhausting`), and it stays exhausting when finitely many of its
sticks are overwritten with values in `[0, 1)`.
-/

namespace RePPL.Distributions.Stick.Rows

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Countable RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel
open Probability.Real.Construction.Dedekind

/-- A table keyed by a sort and an index, read as raw reals on its measurable
carrier. -/
noncomputable def tableRaw {sort : Ty} (sortKey : Key sort)
    (table : (space (.arrow (.product sort .nat) (.real .positive))).Carrier) :
    (atomic (Key.product sortKey .nat).firstOrder).Carrier → Measure.Real.Carrier :=
  fun key => Gamma.Code.inclusion.function
    ((toAtomic (.memo (.product sortKey .nat) (.real .positive))).apply table key)

@[trust_claim] theorem tableRaw_measurable {sort : Ty} (sortKey : Key sort) :
    Measure.MeasurableMap (space (.arrow (.product sort .nat) (.real .positive))).toMeasurable
      (Measure.Space.pi fun _ : (atomic (Key.product sortKey .nat).firstOrder).Carrier =>
        Measure.Real.borel)
      (tableRaw sortKey) :=
  Measure.MeasurableMap.comp (Measure.Space.pi_map (fun _ => Gamma.Code.inclusion.measurable))
    (toAtomic_measurable (.memo (.product sortKey .nat) (.real .positive)))

/-- A memo table keyed by a sort and an index is the product of its body's
laws at the keys, read as raw reals. -/
@[trust_claim] theorem table_product {context : Ctx} {sort : Ty} (sortKey : Key sort)
    (body : Code (.product sort .nat :: context) .prob (.real .positive))
    (bodySafe : Safe body Measure.Set.univ) (input : (environment context).Carrier) :
    Measure.Pi.IsProduct
      ((SFinite.ofProbability (meaning (Code.mem (.product sortKey .nat) body)
          (Safe.mem_firstOrder _ bodySafe (.real .positive)) input)).val.map
        (tableRaw sortKey) (tableRaw_measurable sortKey))
      (fun key =>
        (lawMeasure .prob (.real .positive)
          (meaning body bodySafe (ofAtomic (Key.product sortKey .nat).firstOrder key, input))).map
          Gamma.Code.inclusion.function Gamma.Code.inclusion.measurable) := by
  have product :=
    (memValue_isProduct (.product sortKey .nat) (.real .positive) (meaning body bodySafe)
        input).map
      (fun _ => Gamma.Code.inclusion.function) (fun _ => Gamma.Code.inclusion.measurable)
  have read := congrArg (fun hom => Hom.toFun hom input)
    (Values.mem_firstOrder (.product sortKey .nat) body bodySafe (.real .positive))
  change meaning (Code.mem (.product sortKey .nat) body) _ input = _ at read
  rw [read]
  change Measure.Pi.IsProduct
    ((lawMeasure .prob (.memo (.product sortKey .nat) (.real .positive))
      (memValue (.product sortKey .nat) (.real .positive) (meaning body bodySafe) input)).map _ _)
    (fun key => (lawMeasure .prob (.real .positive) (meaning body bodySafe
      (ofAtomic (Key.product sortKey .nat).firstOrder key, input))).map _ _) at product
  rw [lawMeasure_eq .prob (.memo (.product sortKey .nat) (.real .positive))] at product
  have composed := Measure.Measure.map_comp
    (SFinite.ofProbability (memValue (.product sortKey .nat) (.real .positive)
      (meaning body bodySafe) input)).val
    (toAtomic (.memo (.product sortKey .nat) (.real .positive))).toFun
    (fun point key => Gamma.Code.inclusion.function (point key))
    (toAtomic_measurable (.memo (.product sortKey .nat) (.real .positive)))
    (Measure.Space.pi_map (fun _ => Gamma.Code.inclusion.measurable))
  exact composed ▸ product

/-- A sort's code, read from the table's measurable carrier. -/
noncomputable def sortCode {sort : Ty} (sortKey : Key sort)
    (value : (atomic sortKey.firstOrder).Carrier) : Nat :=
  (sortKey.enumeration Carrier.Base.base).encode (show sort.denote Carrier.Base.base from value)

@[trust_claim] theorem sortCode_injective {sort : Ty} (sortKey : Key sort) :
    Function.Injective (sortCode sortKey) := fun _ _ same => encode_injective sortKey same

/-- A memo table whose body draws Pitman-Yor sticks at each sort's parameters has
almost surely every row exhausting: in `[0, 1)`, with weights summing to one. -/
@[trust_claim] theorem table_rows_exhausting {context : Ctx} {sort : Ty} (sortKey : Key sort)
    (body : Code (.product sort .nat :: context) .prob (.real .positive))
    (bodySafe : Safe body Measure.Set.univ)
    (theta discount : (atomic sortKey.firstOrder).Carrier → (environment context).Carrier →
      Measure.Real.Carrier)
    (nonnegative : ∀ sort input, le zero (discount sort input))
    (belowOne : ∀ sort input, lt (discount sort input) one)
    (admissible : ∀ sort input, lt (neg (discount sort input)) (theta sort input))
    (law : ∀ sort (index : Nat) input,
      (lawMeasure .prob (.real .positive) (meaning body bodySafe
          (ofAtomic (Key.product sortKey .nat).firstOrder (sort, index), input))).map
        Gamma.Code.inclusion.function Gamma.Code.inclusion.measurable =
      Measure.Stick.pitmanYorLaws (theta sort input) (discount sort input) index)
    (input : (environment context).Carrier) :
    (SFinite.ofProbability (meaning (Code.mem (.product sortKey .nat) body)
        (Safe.mem_firstOrder _ bodySafe (.real .positive)) input)).val.AE fun table =>
      ∀ sort, Measure.Stick.ExhaustingRow fun index => tableRaw sortKey table (sort, index) := by
  have product := (table_product sortKey body bodySafe input).congr_laws
    (other := fun key : (atomic sortKey.firstOrder).Carrier × Nat =>
      Measure.Stick.pitmanYorLaws (theta key.1 input) (discount key.1 input) key.2)
    fun key => law key.1 key.2 input
  exact Measure.Measure.AE.of_map (tableRaw sortKey) (tableRaw_measurable sortKey)
    (Measure.Stick.rows_exhausting_ae (sortCode sortKey) (sortCode_injective sortKey)
      (theta := fun sort => theta sort input) (discount := fun sort => discount sort input)
      product (fun sort => nonnegative sort input) (fun sort => belowOne sort input)
      fun sort => admissible sort input)

/-- An exhausting row of sticks is one the stick search is safe on: every stick
is at most one and the weights sum to one. Being exhausting, unlike being good,
survives overwriting finitely many sticks with values in `[0, 1)`
(`Measure.Stick.ExhaustingRow.overlay`). -/
@[trust_claim] theorem goodSticks_of_exhausting
    (input : (environment [.arrow .nat (.real .positive)]).Carrier)
    (exhausting : Measure.Stick.ExhaustingRow (Stick.Support.rawTable input)) :
    Stick.Support.GoodSticks input :=
  ⟨fun index => (exhausting.1 index).1.2, exhausting.2⟩

/-- The ratio-of-Gammas Beta code, read at a substitution of its two
parameters: the Beta value at their readings. -/
@[trust_claim] theorem gammaRatio_subst_read {context : Ctx}
    (substitution : Substitution [.real .positive, .real .positive] context)
    (images : ∀ {ty : Ty} (boundVar : Var [.real .positive, .real .positive] ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (safe : Safe (Beta.Code.gammaRatio.subst substitution) Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Beta.Code.gammaRatio.subst substitution) safe input =
      Beta.Code.value (meaning (substitution .head) (images .head) input,
        meaning (substitution (.tail .head)) (images (.tail .head)) input, ()) :=
  (subst_at Beta.Code.gammaRatio Beta.Law.gammaRatio_safe substitution images safe input
      (meaning (substitution .head) (images .head) input,
        meaning (substitution (.tail .head)) (images (.tail .head)) input, ()) fun {ty} v => by
        cases v with
        | head => rfl
        | tail v =>
            cases v with
            | head => rfl
            | tail v => nomatch v).trans (Beta.Law.gammaRatio_law _ _)

end RePPL.Distributions.Stick.Rows
