import RePPL.Choir.Law.Finite
import RePPL.Ch.Finite.Sound.Represent
import Trust.Claim

/-! A budgeted finite table represents the law at the same budget.

`Within budget code environment mu` says that the module of `code` computes
the finite table `mu` at `environment`, and `WithinLaw budget code law` says
that it computes the law `law`. Wherever both hold, the table represents the
law at every input related to the environment (`Within.represents`), and a
closed program's module has a law its table represents
(`lowerWithin_represents`). At a first-order result the law's measure is the
table's (`lowerWithin_lawMeasure`).

The law is s-finite and may fall short of the code's meaning by the mass of
running out, and the table falls short by the same mass: a loop's table is
`Finite.Table.acceptedWithin` of its attempt's, and its law is `accepted` of
its attempt's, and the two drop the exhausted run alike
(`acceptedWithin_represents`).

The proof is one induction over `Within`. An admitted leaf is
`Finite.table_represents`. A bind reads its body only at its source table's
rows, a case only its selected branch, and a map only its defined factors.
`WithinLaw` is inverted at the code's head (`WithinLaw.inv`), and a lowered
law reads as the composition of its children's meanings.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib

/-! ### Inverting the law at a head -/

/-- A law at a budget composes its children's laws as the code's head says:
a bind binds, a case selects, a map multiplies, and a loop accepts. A lowered
code's law is its meaning, and its meaning composes its children's meanings
the same way. -/
theorem WithinLaw.inv {budget : Nat} {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty}
    {law : QuasiBorel.Hom (environment context) (laws .sfin (space ty))}
    (lawful : WithinLaw budget code law) :
    match code with
    | .bind source body => ∃ sourceLaw bodyLaw, WithinLaw budget source sourceLaw ∧
        WithinLaw budget body bodyLaw ∧
        law = Laws.bindContext .sfin sourceLaw
          (QuasiBorel.Hom.comp bodyLaw (QuasiBorel.Space.swap _ _))
    | .sumCases scrutinee onLeft onRight =>
        ∃ (interpretable : Interpretable scrutinee) (leftLaw : _) (rightLaw : _),
        WithinLaw budget onLeft leftLaw ∧ WithinLaw budget onRight rightLaw ∧
        law = HigherOrder.sumCases (interpret scrutinee interpretable) leftLaw rightLaw
    | .vmap values body => ∃ (interpretable : Interpretable values) (bodyLaw : _),
        WithinLaw budget body bodyLaw ∧ law = vmapValue (interpret values interpretable) bodyLaw
    | .recur body => ∀ attempt : Code context .prob (.sum .unit ty),
        HEq (Phrase.recur body) (Code.loop attempt) →
        ∃ attemptLaw, WithinLaw budget attempt attemptLaw ∧ law = accepted attemptLaw budget
    | _ => True := by
  cases lawful with
  | leaf lowered interpretable =>
      cases code with
      | bind source body =>
          simp only [Phrase.lowered, Bool.and_eq_true] at lowered
          exact ⟨_, _, .leaf lowered.1 interpretable.1, .leaf lowered.2 interpretable.2,
            (embed_interpret_bind source body interpretable).symm⟩
      | sumCases scrutinee onLeft onRight =>
          simp only [Phrase.lowered, Bool.and_eq_true] at lowered
          exact ⟨interpretable.1, _, _, .leaf lowered.2.1 interpretable.2.1,
            .leaf lowered.2.2 interpretable.2.2,
            (embed_interpret_sumCases scrutinee onLeft onRight interpretable).symm⟩
      | vmap values body =>
          simp only [Phrase.lowered, Bool.and_eq_true] at lowered
          exact ⟨interpretable.1, _, .leaf lowered.2 interpretable.2,
            (embed_interpret_vmap values body interpretable).symm⟩
      | recur => simp [Phrase.lowered] at lowered
      | _ => trivial
  | @loop _ _ attempt _ attemptLawful _ =>
      intro other same
      obtain rfl := Code.loop_injective attempt other (eq_of_heq same)
      exact ⟨_, attemptLawful, rfl⟩
  | bind sourceLawful bodyLawful => exact ⟨_, _, sourceLawful, bodyLawful, rfl⟩
  | sumCases _ interpretable leftLawful rightLawful =>
      exact ⟨interpretable, _, _, leftLawful, rightLawful, rfl⟩
  | vmap _ interpretable bodyLawful => exact ⟨interpretable, _, bodyLawful, rfl⟩
  | iterate => trivial

/-! ### Represented parts compose -/

/-- A bind of a represented source against a kernel that is represented at
every related point of every row is represented. The body is read only at the
source table's rows. -/
theorem represents_bindContext {context : Ctx} {first ty : Ty}
    (sourceLaw : QuasiBorel.Hom (environment context) (laws .sfin (space first)))
    (kernel : QuasiBorel.Hom (QuasiBorel.Space.product (environment context) (space first))
      (laws .sfin (space ty)))
    (semantic : (environment context).Carrier)
    {table : Finite.Table (first.denote Finite.base)}
    (family : first.denote Finite.base → Finite.Table (ty.denote Finite.base))
    (source : Finite.TableRepresents first table (sourceLaw semantic))
    (each : ∀ row ∈ table.weights, ∀ point, Finite.ValueRelated first row.1 point →
      Finite.TableRepresents ty (family row.1) (QuasiBorel.Space.curry kernel semantic point)) :
    Finite.TableRepresents ty (table.bind family)
      (Laws.bindContext .sfin sourceLaw kernel semantic) := by
  obtain ⟨sourceSemantic, sourceRows, sourceEqual⟩ := source
  obtain ⟨target, targetRows, targetEqual⟩ :=
    Finite.RowsRelated.bind sourceRows family (QuasiBorel.Space.curry kernel semantic) each
  refine ⟨target, targetRows, ?_⟩
  rw [Laws.bindContext_apply]
  show (QuasiBorel.SFinite.bind _ _).val = _
  rw [QuasiBorel.SFinite.bind_val, sourceEqual]
  exact targetEqual

/-- The accepted part of `count` attempts. Wherever a table represents an
attempt's s-finite law of outcomes, its accepted part represents the law's,
at every count: both run out to nothing. -/
theorem acceptedWithin_represents {context : Ctx} {ty : Ty}
    (attempt : QuasiBorel.Hom (environment context) (laws .sfin (space (.sum .unit ty))))
    (semantic : (environment context).Carrier)
    {outcomes : Finite.Table ((Ty.sum .unit ty).denote Finite.base)}
    (represents : Finite.TableRepresents (.sum .unit ty) outcomes (attempt semantic)) :
    (count : Nat) →
      Finite.TableRepresents ty (Finite.Table.acceptedWithin outcomes count)
        (accepted attempt count semantic)
  | 0 => ⟨0, .nil, rfl⟩
  | count + 1 => by
      refine represents_bindContext attempt (retryKernel (accepted attempt count)) semantic _
        represents fun row _ point related => ?_
      obtain ⟨outcome, weight⟩ := row
      cases outcome with
      | inl blank =>
          obtain ⟨point, rfl, _⟩ := Finite.ValueRelated.inl related
          rw [retryKernel_inl]
          exact acceptedWithin_represents attempt semantic represents count
      | inr value =>
          obtain ⟨point, rfl, pointRelated⟩ := Finite.ValueRelated.inr related
          rw [retryKernel_inr]
          exact Finite.TableRepresents.pure pointRelated

/-! ### The bridge -/

/-- The bridge. Wherever a code has a budgeted table and a law at the same
budget, the table represents the law at every input related to the table's
environment. -/
@[trust_claim] theorem _root_.RePPL.Choir.Within.represents {budget : Nat} {context : Ctx}
    {grade : Grade} {ty : Ty} {code : Code context grade ty}
    {environment : Env Finite.base context} {mu : Finite.Table (ty.denote Finite.base)}
    (within : Within budget code environment mu) :
    ∀ {law : QuasiBorel.Hom (HigherOrder.environment context) (laws .sfin (space ty))},
      WithinLaw budget code law →
        ∀ semantic, Finite.InputsRelated context environment semantic →
          Finite.TableRepresents ty mu (law semantic) := by
  induction within with
  | @admitted _ _ _ code environment _ lowered _ found =>
      intro law lawful semantic inputs
      rw [lawful.eq_meaning lowered (interpretable_of_lowered code lowered)]
      exact Finite.table_represents code _ environment semantic inputs found
  | loop _ _ attemptRepresents =>
      intro law lawful semantic inputs
      have inverted := lawful.inv
      dsimp only [Code.loop] at inverted
      obtain ⟨attemptLaw, attemptLawful, rfl⟩ := inverted _ HEq.rfl
      exact acceptedWithin_represents attemptLaw semantic
        (attemptRepresents attemptLawful semantic inputs) _
  | bind _ _ _ sourceRepresents bodyRepresents =>
      intro law lawful semantic inputs
      obtain ⟨sourceLaw, bodyLaw, sourceLawful, bodyLawful, rfl⟩ := lawful.inv
      exact represents_bindContext sourceLaw _ semantic _
        (sourceRepresents sourceLawful semantic inputs) fun row member point related =>
          bodyRepresents row.1 ⟨row, member, rfl⟩ bodyLawful (point, semantic)
            (Finite.InputsRelated.cons related inputs)
  | @caseLeft _ _ _ _ _ scrutinee _ _ environment _ _ pure accepted evaluated _ _ leftRepresents =>
      intro law lawful semantic inputs
      obtain ⟨interpretable, leftLaw, rightLaw, leftLawful, _, rfl⟩ := lawful.inv
      have related := Finite.eval_value_related scrutinee (Native.pure pure) environment semantic
        inputs accepted
      rw [evaluated] at related
      obtain ⟨point, equal, pointRelated⟩ := Finite.ValueRelated.inl related
      rw [sumCases_apply]
      rw [show interpret scrutinee interpretable semantic = Sum.inl point from equal]
      exact leftRepresents leftLawful (point, semantic)
        (Finite.InputsRelated.cons pointRelated inputs)
  | @caseRight _ _ _ _ _ scrutinee _ _ environment _ _ pure accepted evaluated _ _
      rightRepresents =>
      intro law lawful semantic inputs
      obtain ⟨interpretable, leftLaw, rightLaw, _, rightLawful, rfl⟩ := lawful.inv
      have related := Finite.eval_value_related scrutinee (Native.pure pure) environment semantic
        inputs accepted
      rw [evaluated] at related
      obtain ⟨point, equal, pointRelated⟩ := Finite.ValueRelated.inr related
      rw [sumCases_apply]
      rw [show interpret scrutinee interpretable semantic = Sum.inr point from equal]
      exact rightRepresents rightLawful (point, semantic)
        (Finite.InputsRelated.cons pointRelated inputs)
  | @vmap _ _ _ _ _ values _ environment tables _ pure accepted _ _ defined bodyRepresents =>
      intro law lawful semantic inputs
      obtain ⟨interpretable, bodyLaw, bodyLawful, rfl⟩ := lawful.inv
      have related := Finite.valueRelated_tensor.mp
        (Finite.eval_value_related values (Native.pure pure) environment semantic inputs accepted)
      rw [vmapValue_apply]
      exact Finite.product_represents (grade := .sfin) tables
        (vmapFactor (interpret values interpretable) bodyLaw) semantic
        (fun index part found => bodyRepresents index part found bodyLawful _
          (Finite.InputsRelated.cons (related index) inputs)) defined

/-- The closed bridge. A closed program with a budgeted table lowers, and its
module has a law that the table represents. -/
@[trust_claim] theorem lowerWithin_represents {budget : Nat} {result : Ty} {code : ⊢ Prob result}
    {mu : Finite.Table (result.denote Finite.base)} (within : Within budget code () mu) :
    ∃ law, lowerWithin budget code = some (moduleOf budget code) ∧
      Module.law result (moduleOf budget code) = some law ∧
      Finite.TableRepresents result mu (law ()) :=
  let ⟨law, lawful⟩ := within.withinLaw
  ⟨law, (lowerWithin_law lawful).1, (lowerWithin_law lawful).2,
    within.represents lawful () ⟨(), trivial, trivial⟩⟩

/-- At a first-order result, the closed module's law has the table's measure.
The law is s-finite: its mass is the table's total, the chance that every loop
accepts within the budget. -/
@[trust_claim] theorem lowerWithin_lawMeasure {budget : Nat} {result : Ty}
    (firstOrder : Semantics.FirstOrder result) {code : ⊢ Prob result}
    {mu : Finite.Table (result.denote Finite.base)} (within : Within budget code () mu) :
    ∃ law, lowerWithin budget code = some (moduleOf budget code) ∧
      Module.law result (moduleOf budget code) = some law ∧
      lawMeasure .sfin firstOrder (law ()) = Finite.embedTable firstOrder mu := by
  obtain ⟨law, lowers, found, semantic, rows, equal⟩ := lowerWithin_represents within
  refine ⟨law, lowers, found, ?_⟩
  rw [lawMeasure_eq, show (Laws.embed .sfin (space result) (law ())).val = _ from equal,
    ← Finite.Table.toMeasure_map _ _ (toAtomic_measurable firstOrder), rows.read firstOrder]
  rfl

end RePPL.Choir.Law
