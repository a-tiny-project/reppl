import RePPL.Ag.Finite.Plan
import RePPL.Ch.Finite.Integral.Bind
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Exact forward marginalization over finite state kernels.

The state must contain everything on which later kernels depend. Equal states
are aggregated after every bind, eliminating the path history. Linear lookup
costs at most K comparisons per generated row when K states are reachable; this
is not a general factor-graph compiler or a claim of constant-cost arithmetic.

Tables are the term evaluator's, so a weight may be any nonnegative term. Two
states are equal when their values are equal as data, which for a real state
is equality of terms: two terms that name the same real in different forms stay
two rows. Aggregating sums weights as terms, and a sum of irrational weights is
a term that grows with the number of rows it sums.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Ch Problib.Probability Problib.Measure Problib.Real

namespace Elimination

variable {State : Type}

/-- Two tables carry the same values and the same integral of every weight,
as reals. Rows may be grouped and ordered differently. -/
def Equivalent (left right : Finite.Table State) : Prop :=
  (∀ value, value ∈ left.weights.map Prod.fst ↔ value ∈ right.weights.map Prod.fst) ∧
  ∀ weight : State → Finite.NNTerm,
    (left.integral weight).denote = (right.integral weight).denote

namespace Equivalent

@[trust_claim] theorem refl (table : Finite.Table State) : Equivalent table table :=
  ⟨fun _ => Iff.rfl, fun _ => rfl⟩

@[trust_claim] theorem symm {left right : Finite.Table State} (equivalent : Equivalent left right) :
    Equivalent right left :=
  ⟨fun value => (equivalent.1 value).symm, fun weight => (equivalent.2 weight).symm⟩

@[trust_claim] theorem trans {first second third : Finite.Table State} (left : Equivalent first second)
    (right : Equivalent second third) : Equivalent first third :=
  ⟨fun value => (left.1 value).trans (right.1 value),
    fun weight => (left.2 weight).trans (right.2 weight)⟩

end Equivalent

/-- The values of a bind are the values of the kernel at the source's values. -/
@[trust_claim] theorem values_bind {Next : Type} (table : Finite.Table State)
    (kernel : State → Finite.Table Next) (value : Next) :
    value ∈ (table.bind kernel).weights.map Prod.fst ↔
      ∃ row ∈ table.weights, value ∈ (kernel row.1).weights.map Prod.fst := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact ⟨(fun member => nomatch member), (fun ⟨_, member, _⟩ => nomatch member)⟩
  | cons row rest ih =>
      have step : (Finite.Table.bind ⟨row :: rest⟩ kernel).weights =
          ((kernel row.1).scale row.2).weights ++ (Finite.Table.bind ⟨rest⟩ kernel).weights :=
        rfl
      have scaled : ((kernel row.1).scale row.2).weights.map Prod.fst =
          (kernel row.1).weights.map Prod.fst := by
        simp only [Finite.Table.scale, List.map_map]
        rfl
      rw [step, List.map_append, List.mem_append, scaled, ih]
      constructor
      · rintro (here | ⟨other, member, there⟩)
        · exact ⟨row, List.mem_cons_self .., here⟩
        · exact ⟨other, List.mem_cons_of_mem _ member, there⟩
      · rintro ⟨other, member, there⟩
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact Or.inl there
        · exact Or.inr ⟨other, later, there⟩

/-- Binding one kernel keeps two tables equivalent. -/
@[trust_claim] theorem Equivalent.bind {Next : Type} {left right : Finite.Table State}
    (equivalent : Equivalent left right) (kernel : State → Finite.Table Next) :
    Equivalent (left.bind kernel) (right.bind kernel) := by
  refine ⟨fun value => ?_, fun weight => ?_⟩
  · rw [values_bind, values_bind]
    constructor
    · rintro ⟨row, member, there⟩
      obtain ⟨other, otherMember, same⟩ :=
        List.mem_map.mp ((equivalent.1 row.1).mp (List.mem_map_of_mem member))
      exact ⟨other, otherMember, same ▸ there⟩
    · rintro ⟨row, member, there⟩
      obtain ⟨other, otherMember, same⟩ :=
        List.mem_map.mp ((equivalent.1 row.1).mpr (List.mem_map_of_mem member))
      exact ⟨other, otherMember, same ▸ there⟩
  · rw [Finite.Table.integral_bind, Finite.Table.integral_bind]
    exact equivalent.2 _

variable [DecidableEq State]

/-- Insert a weighted state, counting the equality tests actually performed. -/
def insertCounted (value : State) (weight : Finite.NNTerm) :
    List (State × Finite.NNTerm) → List (State × Finite.NNTerm) × Nat
  | [] => ([(value, weight)], 0)
  | (head, mass) :: rest =>
      if value = head then ((head, Finite.NNTerm.add weight mass) :: rest, 1)
      else
        let inserted := insertCounted value weight rest
        ((head, mass) :: inserted.1, inserted.2 + 1)

/-- Aggregate duplicate rows without changing their integrals. Zero rows remain. -/
def compactCounted : List (State × Finite.NNTerm) → List (State × Finite.NNTerm) × Nat
  | [] => ([], 0)
  | (value, weight) :: rest =>
      let tail := compactCounted rest
      let inserted := insertCounted value weight tail.1
      (inserted.1, tail.2 + inserted.2)

def compact (table : Finite.Table State) : Finite.Table State :=
  ⟨(compactCounted table.weights).1⟩

def rowCount (table : Finite.Table State) : Nat := table.weights.length

@[trust_claim] theorem values_insertCounted (value : State) (weight : Finite.NNTerm)
    (rows : List (State × Finite.NNTerm)) (other : State) :
    other ∈ (insertCounted value weight rows).1.map Prod.fst ↔
      other = value ∨ other ∈ rows.map Prod.fst := by
  induction rows with
  | nil => simp [insertCounted]
  | cons row rest ih =>
      obtain ⟨head, mass⟩ := row
      by_cases equal : value = head
      · subst equal
        simp [insertCounted]
      · have step : (insertCounted value weight ((head, mass) :: rest)).1 =
            (head, mass) :: (insertCounted value weight rest).1 := by
          simp [insertCounted, equal]
        rw [step, List.map_cons, List.mem_cons, ih, List.map_cons, List.mem_cons]
        constructor
        · rintro (here | there | later)
          · exact Or.inr (Or.inl here)
          · exact Or.inl there
          · exact Or.inr (Or.inr later)
        · rintro (there | here | later)
          · exact Or.inr (Or.inl there)
          · exact Or.inl here
          · exact Or.inr (Or.inr later)

@[trust_claim] theorem integral_insertCounted (value : State) (weight : Finite.NNTerm)
    (rows : List (State × Finite.NNTerm)) (integrand : State → Finite.NNTerm) :
    ((Finite.Table.mk (insertCounted value weight rows).1).integral integrand).denote =
      NNReal.add (NNReal.mul weight.denote (integrand value).denote)
        ((Finite.Table.mk rows).integral integrand).denote := by
  induction rows with
  | nil => exact Finite.Table.integral_cons value weight [] integrand
  | cons row rest ih =>
      obtain ⟨head, mass⟩ := row
      by_cases equal : value = head
      · subst equal
        have step : (insertCounted value weight ((value, mass) :: rest)).1 =
            (value, Finite.NNTerm.add weight mass) :: rest := by
          simp [insertCounted]
        rw [step, Finite.Table.integral_cons, Finite.Table.integral_cons,
          Finite.NNTerm.denote_add, NNReal.add_mul, NNReal.add_assoc]
      · have step : (insertCounted value weight ((head, mass) :: rest)).1 =
            (head, mass) :: (insertCounted value weight rest).1 := by
          simp [insertCounted, equal]
        rw [step, Finite.Table.integral_cons, ih, Finite.Table.integral_cons,
          ← NNReal.add_assoc, NNReal.add_comm (NNReal.mul mass.denote _), NNReal.add_assoc]

@[trust_claim] theorem values_compactCounted (rows : List (State × Finite.NNTerm)) (other : State) :
    other ∈ (compactCounted rows).1.map Prod.fst ↔ other ∈ rows.map Prod.fst := by
  induction rows with
  | nil => exact Iff.rfl
  | cons row rest ih =>
      obtain ⟨value, weight⟩ := row
      show other ∈ (insertCounted value weight (compactCounted rest).1).1.map Prod.fst ↔ _
      rw [values_insertCounted, ih, List.map_cons, List.mem_cons]

@[trust_claim] theorem integral_compactCounted (rows : List (State × Finite.NNTerm))
    (integrand : State → Finite.NNTerm) :
    ((Finite.Table.mk (compactCounted rows).1).integral integrand).denote =
      ((Finite.Table.mk rows).integral integrand).denote := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      obtain ⟨value, weight⟩ := row
      show ((Finite.Table.mk (insertCounted value weight (compactCounted rest).1).1).integral
        integrand).denote = _
      rw [integral_insertCounted, ih, Finite.Table.integral_cons]

@[trust_claim] theorem compact_equivalent (table : Finite.Table State) : Equivalent (compact table) table :=
  ⟨values_compactCounted table.weights, integral_compactCounted table.weights⟩

/-- Logical work of the instrumented evaluator. Counts exclude proof checking,
row-count instrumentation, and variable-cost term arithmetic. -/
structure Work where
  kernelCalls : Nat := 0
  weightedRows : Nat := 0
  comparisons : Nat := 0
  peakExpandedRows : Nat := 0
  deriving Repr, DecidableEq

structure Result (State : Type) where
  table : Finite.Table State
  work : Work

/-- Both modes run the same binds; marginalization additionally aggregates each
expanded table. Counters record executed steps, not an asymptotic formula. -/
def run (aggregate : Bool) (initial : Finite.Table State) :
    List (State → Finite.Table State) → Result State
  | [] => ⟨initial, {}⟩
  | kernel :: rest =>
      let expanded := initial.bind kernel
      let next := if aggregate then compactCounted expanded.weights else (expanded.weights, 0)
      let result := run aggregate ⟨next.1⟩ rest
      let rows := rowCount expanded
      ⟨result.table, {
        kernelCalls := rowCount initial + result.work.kernelCalls
        weightedRows := rows + result.work.weightedRows
        comparisons := next.2 + result.work.comparisons
        peakExpandedRows := max rows result.work.peakExpandedRows }⟩

/-- The canonical path enumerator, before marginalization. -/
def enumerate (initial : Finite.Table State) :
    List (State → Finite.Table State) → Finite.Table State
  | [] => initial
  | kernel :: rest => enumerate (initial.bind kernel) rest

omit [DecidableEq State] in
@[trust_claim] theorem enumerate_congr {left right : Finite.Table State} (equivalent : Equivalent left right)
    (kernels : List (State → Finite.Table State)) :
    Equivalent (enumerate left kernels) (enumerate right kernels) := by
  induction kernels generalizing left right with
  | nil => exact equivalent
  | cons kernel rest ih => exact ih (equivalent.bind kernel)

/-- Each aggregation step preserves the final table's values and integrals. -/
@[trust_claim] theorem run_correct (aggregate : Bool) (initial : Finite.Table State)
    (kernels : List (State → Finite.Table State)) :
    Equivalent (run aggregate initial kernels).table (enumerate initial kernels) := by
  induction kernels generalizing initial with
  | nil => exact Equivalent.refl _
  | cons kernel rest ih =>
      cases aggregate with
      | false => exact ih (initial.bind kernel)
      | true =>
          exact (ih (compact (initial.bind kernel))).trans
            (enumerate_congr (compact_equivalent _) rest)

@[trust_claim] theorem modes_agree (initial : Finite.Table State)
    (kernels : List (State → Finite.Table State)) :
    Equivalent (run true initial kernels).table (run false initial kernels).table :=
  (run_correct true initial kernels).trans (run_correct false initial kernels).symm

omit [DecidableEq State] in
/-- An equivalent table integrates every weight its partner integrates, to the
same real. -/
@[trust_claim] theorem Equivalent.integral? {left right : Finite.Table State} (equivalent : Equivalent left right)
    {weight? : State → Option Finite.NNTerm} {total : Finite.NNTerm}
    (weighed : Ag.integral? left weight? = some total) :
    Ag.integral? right weight? =
        some (right.integral fun value => (weight? value).getD Finite.NNTerm.zero) ∧
      (right.integral fun value => (weight? value).getD Finite.NNTerm.zero).denote =
        total.denote := by
  unfold Ag.integral? at weighed
  split at weighed
  · rename_i every
    cases weighed
    have covered : (right.weights.all fun row => (weight? row.1).isSome) = true :=
      List.all_eq_true.mpr fun row member => by
        obtain ⟨other, otherMember, same⟩ :=
          List.mem_map.mp ((equivalent.1 row.1).mpr (List.mem_map_of_mem member))
        rw [← same]
        exact List.all_eq_true.mp every other otherMember
    refine ⟨?_, (equivalent.2 _).symm⟩
    unfold Ag.integral?
    simp only [covered, ↓reduceIte]
  · cases weighed

/-! ### Chains of rational literals

A chain whose tables carry rational literal weights at every state it reaches
keeps them through every bind and aggregation, so its integrals deliver at
every length, where kernel reduction cannot decide them. -/

/-- A weight that is a rational literal. -/
def Literal (weight : Finite.NNTerm) : Prop := weight.rational?.isSome = true

@[trust_claim] theorem literal_ofNNRat (value : NNRat) : Literal (Finite.NNTerm.ofNNRat value) := rfl

@[trust_claim] theorem Literal.spec {weight : Finite.NNTerm} (literal : Literal weight) :
    ∃ value, weight = Finite.NNTerm.ofNNRat value := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp literal
  exact ⟨value, Finite.NNTerm.rational?_spec found⟩

@[trust_claim] theorem Literal.add {left right : Finite.NNTerm} (leftLiteral : Literal left)
    (rightLiteral : Literal right) : Literal (Finite.NNTerm.add left right) := by
  obtain ⟨leftValue, rfl⟩ := leftLiteral.spec
  obtain ⟨rightValue, rfl⟩ := rightLiteral.spec
  rfl

@[trust_claim] theorem Literal.mul {left right : Finite.NNTerm} (leftLiteral : Literal left)
    (rightLiteral : Literal right) : Literal (Finite.NNTerm.mul left right) := by
  obtain ⟨leftValue, rfl⟩ := leftLiteral.spec
  obtain ⟨rightValue, rfl⟩ := rightLiteral.spec
  rfl

/-- Rows at reached values with rational literal weights. -/
def Holds (reaches : State → Prop) (rows : List (State × Finite.NNTerm)) : Prop :=
  ∀ row ∈ rows, reaches row.1 ∧ Literal row.2

omit [DecidableEq State] in
@[trust_claim] theorem holds_bind {reaches : State → Prop} (table : Finite.Table State)
    (kernel : State → Finite.Table State) (start : Holds reaches table.weights)
    (step : ∀ value, reaches value → Holds reaches (kernel value).weights) :
    Holds reaches (table.bind kernel).weights := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact fun _ member => nomatch member
  | cons row rest ih =>
      intro entry member
      have split : entry ∈ ((kernel row.1).scale row.2).weights ∨
          entry ∈ (Finite.Table.bind ⟨rest⟩ kernel).weights :=
        List.mem_append.mp member
      rcases split with scaled | later
      · obtain ⟨source, sourceMember, same⟩ := List.mem_map.mp scaled
        subst same
        have reached := start row (List.mem_cons_self ..)
        have kernelRow := step row.1 reached.1 source sourceMember
        exact ⟨kernelRow.1, reached.2.mul kernelRow.2⟩
      · exact ih (fun other otherMember => start other (List.mem_cons_of_mem _ otherMember))
          entry later

@[trust_claim] theorem holds_insertCounted {reaches : State → Prop} (value : State) (weight : Finite.NNTerm)
    (rows : List (State × Finite.NNTerm)) (reached : reaches value) (literal : Literal weight)
    (start : Holds reaches rows) : Holds reaches (insertCounted value weight rows).1 := by
  induction rows with
  | nil =>
      intro entry member
      rw [List.mem_singleton.mp member]
      exact ⟨reached, literal⟩
  | cons row rest ih =>
      obtain ⟨head, mass⟩ := row
      have headHolds := start (head, mass) (List.mem_cons_self ..)
      have restHolds : Holds reaches rest :=
        fun other member => start other (List.mem_cons_of_mem _ member)
      by_cases equal : value = head
      · have step : (insertCounted value weight ((head, mass) :: rest)).1 =
            (head, Finite.NNTerm.add weight mass) :: rest := by
          simp [insertCounted, equal]
        rw [step]
        intro entry member
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact ⟨headHolds.1, literal.add headHolds.2⟩
        · exact restHolds entry later
      · have step : (insertCounted value weight ((head, mass) :: rest)).1 =
            (head, mass) :: (insertCounted value weight rest).1 := by
          simp [insertCounted, equal]
        rw [step]
        intro entry member
        rcases List.mem_cons.mp member with same | later
        · subst same
          exact headHolds
        · exact ih restHolds entry later

@[trust_claim] theorem holds_compactCounted {reaches : State → Prop} (rows : List (State × Finite.NNTerm))
    (start : Holds reaches rows) : Holds reaches (compactCounted rows).1 := by
  induction rows with
  | nil => exact start
  | cons row rest ih =>
      obtain ⟨value, weight⟩ := row
      have headHolds := start (value, weight) (List.mem_cons_self ..)
      exact holds_insertCounted value weight (compactCounted rest).1 headHolds.1 headHolds.2
        (ih fun other member => start other (List.mem_cons_of_mem _ member))

@[trust_claim] theorem holds_run {reaches : State → Prop} (aggregate : Bool) (initial : Finite.Table State)
    (kernels : List (State → Finite.Table State)) (start : Holds reaches initial.weights)
    (step : ∀ kernel ∈ kernels, ∀ value, reaches value →
      Holds reaches (kernel value).weights) :
    Holds reaches (run aggregate initial kernels).table.weights := by
  induction kernels generalizing initial with
  | nil => exact start
  | cons kernel rest ih =>
      have bound := holds_bind initial kernel start (step kernel (List.mem_cons_self ..))
      have later := fun other member => step other (List.mem_cons_of_mem kernel member)
      cases aggregate with
      | false => exact ih (initial.bind kernel) bound later
      | true => exact ih (compact (initial.bind kernel)) (holds_compactCounted _ bound) later

omit [DecidableEq State] in
@[trust_claim] theorem literal_integral (rows : List (State × Finite.NNTerm)) (weight : State → Finite.NNTerm)
    (literal : ∀ row ∈ rows, Literal row.2 ∧ Literal (weight row.1)) :
    Literal ((Finite.Table.mk rows).integral weight) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      have head := literal row (List.mem_cons_self ..)
      show Literal (Finite.NNTerm.add (Finite.NNTerm.mul row.2 (weight row.1))
        ((Finite.Table.mk rest).integral weight))
      exact (head.1.mul head.2).add
        (ih fun other member => literal other (List.mem_cons_of_mem _ member))

omit [DecidableEq State] in
/-- A table of rational literal weights, integrated against rational literal
weights at its values, delivers its integral. -/
@[trust_claim] theorem delivers (table : Finite.Table State) (weight? : State → Option Finite.NNTerm)
    (covered : ∀ row ∈ table.weights,
      Literal row.2 ∧ ∃ weight, weight? row.1 = some weight ∧ Literal weight) :
    (integralDelivery? table weight?).toOption.isSome = true := by
  have every : (table.weights.all fun row => (weight? row.1).isSome) = true :=
    List.all_eq_true.mpr fun row member => by
      obtain ⟨_, weight, found, _⟩ := covered row member
      rw [found]
      rfl
  have literal : Literal (table.integral fun value => (weight? value).getD Finite.NNTerm.zero) :=
    literal_integral table.weights _ fun row member => by
      obtain ⟨rowLiteral, weight, found, weightLiteral⟩ := covered row member
      refine ⟨rowLiteral, ?_⟩
      rw [found]
      exact weightLiteral
  have weighed : Ag.integral? table weight? =
      some (table.integral fun value => (weight? value).getD Finite.NNTerm.zero) := by
    unfold Ag.integral?
    simp only [every, ↓reduceIte]
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp literal
  unfold integralDelivery?
  split
  · next missing => rw [weighed] at missing; cases missing
  · next total equation =>
      rw [weighed] at equation
      cases equation
      unfold deliver?
      split
      · rfl
      · next refused => rw [found] at refused; cases refused

end Elimination

/-- An alternative finite representation of the original source. `target` is
the term evaluator's table of the source, while `table` may aggregate or
reorder its rows. Keeping the target as an index lets exhibit-only clients
compute from the compact table without constructing the canonical output at
runtime. -/
structure FiniteRepresentation {grade : Grade} {result : Ty}
    (source : Code [] grade result) (target : Finite.Table (result.denote Finite.base)) where
  table : Finite.Table (result.denote Finite.base)
  denotation : Finite.Out source () target
  equivalent : Elimination.Equivalent table target

namespace FiniteRepresentation

variable {grade : Grade} {result : Ty} {source : Code [] grade result}
  {target : Finite.Table (result.denote Finite.base)}

/-- The integral of an integrand over the chosen representation, delivered as
code. Its target sits in the proof, so reading the exhibit evaluates only the
chosen representation. The source needs only some interpretation. The delivery
is decided by kernel reduction, or by `rfl` where the table is symbolic, or
supplied where it holds at every length of a chain (`Elimination.delivers`). -/
@[trust_claim] def integrateWith {resultType : Semantics.FirstOrder result}
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop}
    (representation : FiniteRepresentation source target)
    (integrand : ExactIntegrand resultType Integrates)
    (interpreted : Nonempty (Semantics.Interpretation Semantics.FirstOrderContext.nil
      resultType source))
    (delivered : (integralDelivery? representation.table integrand.weight?).toOption.isSome =
      true := by first | decide +kernel | rfl | assumption) :
    IntegralAnswer source integrand :=
  let delivery := (integralDelivery? representation.table integrand.weight?).toOption.get delivered
  let transfer := representation.equivalent.integral? delivery.weighed
  exactIntegrate source representation.denotation integrand transfer.1
    { delivery.delivered with same := delivery.delivered.same.trans transfer.2.symm }
    interpreted

/-- `integrateWith` at a buildable source. -/
@[trust_claim] def integrate {resultType : Semantics.FirstOrder result}
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop}
    (representation : FiniteRepresentation source target)
    (integrand : ExactIntegrand resultType Integrates)
    (firstOrder : Semantics.FirstOrder result := by first_order)
    (buildable : Semantics.Buildable source := by rfl)
    (delivered : (integralDelivery? representation.table integrand.weight?).toOption.isSome =
      true := by first | decide +kernel | rfl | assumption) :
    IntegralAnswer source integrand :=
  representation.integrateWith integrand
    ⟨Semantics.Interpretation.ofBuildable Semantics.FirstOrderContext.nil firstOrder source
      buildable⟩ delivered

/-- Source evidence and extensional reconstruction remain ordinary Lean goals. -/
@[trust_claim] def plan (source : Code [] grade result) (target : Finite.Table (result.denote Finite.base))
    (table : Finite.Table (result.denote Finite.base)) :
    Refinement (FiniteRepresentation source target) where
  Premise := PLift (Finite.Out source () target ∧ Elimination.Equivalent table target)
  reconstruct evidence := ⟨table, evidence.down.1, evidence.down.2⟩

/-- A source's table is its own representation. -/
@[trust_claim] def ofTable (table : FiniteTable source) : FiniteRepresentation source table.val :=
  ⟨table.val, table.property, Elimination.Equivalent.refl _⟩

/-- A source's output table is represented by its own rows. -/
@[trust_claim] def ofOut (out : Finite.Out source () target) : FiniteRepresentation source target :=
  ⟨target, out, Elimination.Equivalent.refl _⟩

/-- Every interpretation of a represented source is its target's measure. -/
@[trust_claim] theorem sound (representation : FiniteRepresentation source target)
    {resultType : Semantics.FirstOrder result}
    (interpretation : Semantics.Interpretation Semantics.FirstOrderContext.nil resultType source) :
    ⟦interpretation⟧ () = Finite.embedTable resultType target :=
  Finite.sound interpretation representation.denotation

end FiniteRepresentation

/-- A Boolean rational table read as terms weighs each point by its mass. -/
@[trust_claim] theorem embedTable_ofFinite_bool {resultType : Semantics.FirstOrder (ty% 𝔹)}
    (measure : FiniteMeasure Bool) (point : Bool) :
    Finite.embedTable resultType (Finite.Table.ofFinite measure) (Set.singleton point) =
      (measure.mass point).toENNReal := by
  rw [Finite.embedTable_ofFinite_apply resultType measure (resultType.singleton_measurable _),
    FiniteMeasure.mass_eq_integral_indicator]
  congr 2
  funext value
  unfold Finite.regionWeight
  by_cases equal : value = point
  · rw [ite_eq_left equal]
    exact ite_eq_left (@decide_eq_true (Set.singleton point (Finite.embed resultType value))
      (Classical.propDecidable _) equal)
  · rw [ite_eq_right equal]
    exact ite_eq_right fun holds => equal
      (@of_decide_eq_true (Set.singleton point (Finite.embed resultType value))
        (Classical.propDecidable _) holds)

/-- The density entry at a Boolean point, with a rational density. -/
@[trust_claim] def boolEntry {resultType : Semantics.FirstOrder (ty% 𝔹)} (point : Bool) (density : NNRat) :
    DensityEntry resultType where
  point
  density := Finite.NNTerm.ofNNRat density
  test := boolTest point
  value := .nnrat density
  testPure := by cases point <;> rfl
  valuePure := rfl
  test_iff _ input := by
    rw [boolTest_eval]
    exact beq_iff_eq
  value_eval _ _ := rfl

/-- The density of a Boolean table with rational literal weights against a
rational reference, from absolute continuity, which a symbolic table can
supply as a proof. The rationals are the program's literals. -/
@[trust_claim] def FiniteRepresentation.boolDensity {grade : Grade} {source : Code [] grade (ty% 𝔹)}
    {target : FiniteMeasure Bool}
    (representation : FiniteRepresentation source (Finite.Table.ofFinite target))
    (reference : FiniteMeasure Bool)
    (absoluteContinuity : FiniteMeasure.AbsolutelyContinuous target reference)
    {resultType : Semantics.FirstOrder (ty% 𝔹)}
    (interpreted : Nonempty (Semantics.Interpretation Semantics.FirstOrderContext.nil
      resultType source)) :
    DensityAnswer source (Finite.Table.ofFinite reference) resultType :=
  let density := FiniteMeasure.densityOf target reference
  tableDensity source representation.sound _
    { entries := [boolEntry false (density false), boolEntry true (density true)]
      total := rfl
      distinct := List.pairwise_pair.mpr Bool.false_ne_true
      law := fun entry member => by
        have point : ∀ point, Finite.embedTable resultType (Finite.Table.ofFinite target)
            (Set.singleton point) = ENNReal.mul
              (Finite.embedTable resultType (Finite.Table.ofFinite reference)
                (Set.singleton point)) (density point).toENNReal := fun point => by
          rw [embedTable_ofFinite_bool, embedTable_ofFinite_bool,
            FiniteMeasure.densityOf_isDensity absoluteContinuity point, NNRat.toENNReal_mul]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same <;> subst same <;> exact point _
      outside := fun point outside => by
        cases point
        · exact absurd rfl (outside _ (List.mem_cons_self ..))
        · exact absurd rfl (outside _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) }
    interpreted

/-- A finite Markov kernel with the term evaluator's table at every state a
chain reaches. `reaches` names those states, and the kernel's table keeps the
chain inside them, so a kernel needs a table only where the chain can be. -/
structure FiniteKernel (state : Ty) (reaches : state.denote Finite.base → Prop) where
  code : [state] ⊢ Measure state
  table : state.denote Finite.base → Finite.Table (state.denote Finite.base)
  correct : ∀ value, reaches value → Finite.Out code (value, ()) (table value)
  closed : ∀ value, reaches value → ∀ row ∈ (table value).weights, reaches row.1

namespace Elimination

variable {state : Ty} {reaches : state.denote Finite.base → Prop}

/-- Compose the original Church program before any elimination. -/
def source (initial : ⊢ Measure state) : List (FiniteKernel state reaches) → (⊢ Measure state)
  | [] => initial
  | kernel :: rest => source (.bind initial kernel.code) rest

@[trust_claim] theorem source_out (initial : ⊢ Measure state) (table : FiniteTable initial)
    (kernels : List (FiniteKernel state reaches))
    (start : ∀ row ∈ table.val.weights, reaches row.1) :
    Finite.Out (source initial kernels) ()
      (enumerate table.val (kernels.map FiniteKernel.table)) := by
  induction kernels generalizing initial with
  | nil => exact table.property
  | cons kernel rest ih =>
      let bound : FiniteTable (.bind initial kernel.code) :=
        ⟨table.val.bind kernel.table, Finite.Out.bind_rows table.property fun row member =>
          kernel.correct row.1 (start row member)⟩
      refine ih _ bound fun row member => ?_
      obtain ⟨other, otherMember, there⟩ :=
        (values_bind table.val kernel.table row.1).mp (List.mem_map_of_mem member)
      obtain ⟨next, nextMember, same⟩ := List.mem_map.mp there
      rw [← same]
      exact kernel.closed other.1 (start other otherMember) next nextMember

/-- A chain whose initial code and kernel codes are buildable is buildable at
every length, over a first-order state. -/
@[trust_claim] theorem source_buildable (initial : ⊢ Measure state) (kernels : List (FiniteKernel state reaches))
    (stateType : (Semantics.firstOrder? state).isSome = true)
    (initialBuildable : Semantics.Buildable initial)
    (kernelsBuildable : ∀ kernel ∈ kernels, Semantics.Buildable kernel.code) :
    Semantics.Buildable (source initial kernels) := by
  induction kernels generalizing initial with
  | nil => exact initialBuildable
  | cons kernel rest ih =>
      apply ih
      · change ((_ && _) && _) = true
        simp only [Bool.and_eq_true]
        exact ⟨⟨stateType, initialBuildable⟩,
          kernelsBuildable kernel (List.mem_cons_self ..)⟩
      · exact fun other member => kernelsBuildable other (List.mem_cons_of_mem _ member)

/-- Checked forward elimination retains the complete untransformed source. -/
@[trust_claim] def representation [DecidableEq (state.denote Finite.base)]
    (initial : ⊢ Measure state) (table : FiniteTable initial)
    (kernels : List (FiniteKernel state reaches))
    (start : ∀ row ∈ table.val.weights, reaches row.1) :
    FiniteRepresentation (source initial kernels)
      (enumerate table.val (kernels.map FiniteKernel.table)) where
  table := (run true table.val (kernels.map FiniteKernel.table)).table
  denotation := source_out initial table kernels start
  equivalent := run_correct true table.val (kernels.map FiniteKernel.table)

end Elimination

end RePPL.Ag
