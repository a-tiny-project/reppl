import RePPL.Ag.Finite.Rows.Uniform

/-! The row compiler.

Admission runs in three bounded steps before any row exists.

* Fuel bounds the source. `spend` charges one unit per syntax node and stops at
  the first node the fuel cannot pay for, so it visits at most `fuel + 1`
  nodes of a source of any size. Recognition then reads the admitted source
  once, node by node, and builds a plan: which rule answers each node. Fuel
  accounts for the source alone. The rows a draw decodes are built rows, and
  the node budget bounds them.
* The plan's figures bound its table: its row count, the syntax nodes of its
  rows, and its widest outcome. `checkedFigures` forms each node's figures from
  its children's and checks them against the row and node budgets at that
  node, so no figure is formed from a child already over budget.
* Only then does the plan build its table. A draw whose rows read it other
  than through one threshold has no table, and the compiler refuses it as
  continuous dependence.

An exceeded budget is a named refusal, never a partial table. `Plan.sound`
proves the law of every table a plan builds, at every outer input, so the
budgets only decline compilation earlier and never touch the law. -/

set_option autoImplicit false

namespace RePPL.Ag.Rows

open RePPL.Ch RePPL.Ch.Semantics

/-- Why the compiler gave no table. -/
inductive Refusal where
  /-- The source has more than `limit` nodes. Admission read at most
  `limit + 1` of them. -/
  | fuel (limit : Nat)
  /-- A part of the table could have more rows than allowed. `count` is the
  figure of the first part found over the limit, a lower bound on the
  table's. -/
  | rows (count limit : Nat)
  /-- A part of the table's syntax could exceed the node budget. `bound` is
  the figure of the first part found over the limit. -/
  | nodes (bound limit : Nat)
  /-- A Uniform draw is read other than through one threshold. -/
  | continuous
  /-- A value the rows would carry is not pure. -/
  | impure
  /-- The source uses a form the row rules do not cover. -/
  | unsupported (form : String)
  deriving DecidableEq, Repr, Inhabited

/-- The budgets of one compilation. The defaults are the notebook's symbolic
row limits. -/
structure Limits where
  rows : Nat := 4096
  nodes : Nat := 262144
  fuel : Nat := 262144
  deriving DecidableEq, Repr, Inhabited

/-- Which rule answers each node of the source. -/
@[trust_claim] inductive Plan : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → Type where
  | ret {context : Ctx} {ty : Ty} {value : context ⊢ ty} (pure : Pure value) :
      Plan (Code.ret value)
  | score {context : Ctx} {weight : context ⊢ ℝ≥0} (pure : Pure weight) :
      Plan (Code.score weight)
  | lift {context : Ctx} {ty : Ty} {source : context ⊢ Prob ty} :
      Plan source → Plan (Code.lift source)
  | bind {context : Ctx} {first ty : Ty} {left right : Grade} {source : Code context left first}
      {next : Code (first :: context) right ty} :
      Plan source → Plan next → Plan (Code.bind source next)
  | branch {context : Ctx} {grade : Grade} {ty : Ty} {condition : context ⊢ 𝔹}
      (pure : Pure condition) {onTrue onFalse : Code (.unit :: context) grade ty} :
      Plan onTrue → Plan onFalse →
      Plan (Code.sumCases (Val.ite condition (Val.inl Val.unit) (Val.inr Val.unit)) onTrue onFalse)
  | draw {context : Ctx} {grade : Grade} {ty : Ty} {next : Code (.unitInterval :: context) grade ty} :
      Plan next → Plan (Code.bind (Code.prim .uniform .argsNil) next)

namespace Plan

/-- The plan's table, or none where a draw's rows read it other than through
one threshold. -/
def table : {context : Ctx} → {grade : Grade} → {ty : Ty} → {source : Code context grade ty} →
    Plan source → Option (Table context ty)
  | _, _, _, _, .ret pure => some (Table.ret _ pure)
  | _, _, _, _, .score pure => some (Table.score _ pure)
  | _, _, _, _, .lift body => body.table
  | _, _, _, _, .bind first next =>
      match first.table, next.table with
      | some head, some tail => some (head.bind tail)
      | _, _ => none
  | _, _, _, _, .branch pure onTrue onFalse =>
      match onTrue.table, onFalse.table with
      | some left, some right => some (Table.branch _ pure left right)
      | _, _ => none
  | _, _, _, _, .draw next => next.table.bind drawTable?

end Plan

/-- What the plan's table will hold, known before it is built.

* `rows` bounds the table's row count. It is exact except beneath a draw whose
  rows make no comparison: those settle once, and the figure doubles them.
* `nodes` bounds the sum, over the rows, of the outcome's and the weight's
  syntax nodes (`Phrase.size`).
* `widest` bounds the largest outcome's nodes. -/
structure Figures where
  rows : Nat
  nodes : Nat
  widest : Nat
  deriving Repr

/-- The nodes a draw adds to each settled row's weight: the product node and
the threshold's probability, `toNNReal t` or `toNNReal (1 - t)`, with room to
spare. -/
def drawWeightNodes : Nat := 8

namespace Figures

/-- A return's one row: the value at weight one. -/
def ret (size : Nat) : Figures := ⟨1, size + 1, size⟩

/-- A score's one row: the unit at the score's weight. -/
def score (size : Nat) : Figures := ⟨1, size + 1, 1⟩

/-- Every continuation row after every first row. Reading a continuation row
at a first outcome replaces each binder occurrence by that outcome, so the row
grows at most by the factor of the outcome's size. Its weight gains the first
row's weight and a product node. -/
def bind (head tail : Figures) : Figures :=
  ⟨head.rows * tail.rows,
    head.rows * tail.nodes * head.widest + tail.rows * (head.nodes + 2 * head.rows),
    tail.widest * head.widest⟩

/-- Both arms, each weight masked by the condition and a zero. -/
def branch (condition : Nat) (left right : Figures) : Figures :=
  ⟨left.rows + right.rows,
    left.nodes + right.nodes + (left.rows + right.rows) * (condition + 2),
    max left.widest right.widest⟩

/-- Each row settled both ways. Settling never grows a row. -/
def draw (inner : Figures) : Figures :=
  ⟨2 * inner.rows, 2 * (inner.nodes + inner.rows * drawWeightNodes), inner.widest⟩

end Figures

namespace Plan

/-- Check one node's figures against the budgets. -/
def check (limits : Limits) (figures : Figures) : Except Refusal Figures :=
  if figures.rows ≤ limits.rows then
    if figures.nodes ≤ limits.nodes then .ok figures
    else .error (.nodes figures.nodes limits.nodes)
  else .error (.rows figures.rows limits.rows)

/-- The table's figures, from the children's alone, checked at every node.
Each figure only grows from child to parent, so the first node over budget
decides the refusal, and no product is formed from a child over budget. -/
def checkedFigures (limits : Limits) : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    {source : Code context grade ty} → Plan source → Except Refusal Figures
  | _, _, _, _, .ret (value := value) _ => check limits (Figures.ret value.size)
  | _, _, _, _, .score (weight := weight) _ => check limits (Figures.score weight.size)
  | _, _, _, _, .lift body => checkedFigures limits body
  | _, _, _, _, .bind first next => do
      let head ← checkedFigures limits first
      let tail ← checkedFigures limits next
      check limits (head.bind tail)
  | _, _, _, _, .branch (condition := condition) _ onTrue onFalse => do
      let left ← checkedFigures limits onTrue
      let right ← checkedFigures limits onFalse
      check limits (Figures.branch condition.size left right)
  | _, _, _, _, .draw next => do
      let inner ← checkedFigures limits next
      check limits inner.draw

/-- Every table a plan builds satisfies the row relation at every outer
input. -/
@[trust_claim] theorem sound {context : Ctx} {grade : Grade} {ty : Ty}
    {source : Code context grade ty} (plan : Plan source) :
    ∀ {table : Table context ty}, plan.table = some table →
      ∀ (environment : FirstOrderContext context) (result : FirstOrder ty),
        RowsFor environment result source table := by
  induction plan with
  | ret pure =>
      intro table built environment result
      cases built
      exact ret_rows result _ pure
  | score pure =>
      intro table built environment result
      cases built
      cases result
      exact score_rows _ pure
  | lift body bodySound =>
      intro table built environment result
      exact lift_rows result (bodySound built environment result)
  | bind first next firstSound nextSound =>
      intro table built environment result
      simp only [Plan.table] at built
      cases headBuilt : first.table with
      | none => rw [headBuilt] at built; cases built
      | some head =>
          cases tailBuilt : next.table with
          | none => rw [headBuilt, tailBuilt] at built; cases built
          | some tail =>
              rw [headBuilt, tailBuilt] at built
              cases built
              exact bind_rows result (fun firstType => firstSound headBuilt environment firstType)
                (fun firstType =>
                  nextSound tailBuilt (FirstOrderContext.cons firstType environment) result)
  | branch pure onTrue onFalse trueSound falseSound =>
      intro table built environment result
      simp only [Plan.table] at built
      cases leftBuilt : onTrue.table with
      | none => rw [leftBuilt] at built; cases built
      | some left =>
          cases rightBuilt : onFalse.table with
          | none => rw [leftBuilt, rightBuilt] at built; cases built
          | some right =>
              rw [leftBuilt, rightBuilt] at built
              cases built
              exact branch_rows result _ pure
                (fun unitType =>
                  trueSound leftBuilt (FirstOrderContext.cons unitType environment) result)
                (fun unitType =>
                  falseSound rightBuilt (FirstOrderContext.cons unitType environment) result)
  | draw next nextSound =>
      intro table built environment result
      simp only [Plan.table] at built
      cases innerBuilt : next.table with
      | none => rw [innerBuilt] at built; cases built
      | some inner =>
          rw [innerBuilt] at built
          exact draw_rows result
            (fun intervalType =>
              nextSound innerBuilt (FirstOrderContext.cons intervalType environment) result)
            built

end Plan

/-! ### Fuel -/

/-- Pay one unit of fuel and continue with the rest, or stop when none is
left. -/
def pay (fuel : Nat) (next : Nat → Option Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | rest + 1 => next rest

/-- The fuel left after paying one unit for each of the phrase's nodes, or none
once a node finds the fuel spent. It reads at most `fuel + 1` nodes, however
large the phrase, and charges exactly `Phrase.size` when it pays in full. -/
def spend : {context : Ctx} → {judgment : Judgment} → Nat → Phrase context judgment → Option Nat
  | _, _, fuel, .var _ => pay fuel some
  | _, _, fuel, .unit => pay fuel some
  | _, _, fuel, .bool _ => pay fuel some
  | _, _, fuel, .atom _ => pay fuel some
  | _, _, fuel, .atomEq left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .indexEq left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .indexArith _ left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .nat _ => pay fuel some
  | _, _, fuel, .real _ => pay fuel some
  | _, _, fuel, .nnrat _ => pay fuel some
  | _, _, fuel, .positive _ => pay fuel some
  | _, _, fuel, .interval _ => pay fuel some
  | _, _, fuel, .literal _ _ => pay fuel some
  | _, _, fuel, .pair left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .projectFirst child => pay fuel fun rest => spend rest child
  | _, _, fuel, .projectSecond child => pay fuel fun rest => spend rest child
  | _, _, fuel, .inl child => pay fuel fun rest => spend rest child
  | _, _, fuel, .inr child => pay fuel fun rest => spend rest child
  | _, _, fuel, .valueSumCases first second third =>
      pay fuel fun rest =>
        ((spend rest first).bind fun rest => spend rest second).bind fun rest => spend rest third
  | _, _, fuel, .lam child => pay fuel fun rest => spend rest child
  | _, _, fuel, .app left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .ite first second third =>
      pay fuel fun rest =>
        ((spend rest first).bind fun rest => spend rest second).bind fun rest => spend rest third
  | _, _, fuel, .binary _ left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .nullary _ => pay fuel some
  | _, _, fuel, .unary _ child => pay fuel fun rest => spend rest child
  | _, _, fuel, .reduce _ _ child => pay fuel fun rest => spend rest child
  | _, _, fuel, .tabulate child => pay fuel fun rest => spend rest child
  | _, _, fuel, .tensorIndex left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .listNil => pay fuel some
  | _, _, fuel, .listCons left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .listView child => pay fuel fun rest => spend rest child
  | _, _, fuel, .listFold first second third =>
      pay fuel fun rest =>
        ((spend rest first).bind fun rest => spend rest second).bind fun rest => spend rest third
  | _, _, fuel, .argsNil => pay fuel some
  | _, _, fuel, .argsCons left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .ret child => pay fuel fun rest => spend rest child
  | _, _, fuel, .realFn _ child => pay fuel fun rest => spend rest child
  | _, _, fuel, .prim _ child => pay fuel fun rest => spend rest child
  | _, _, fuel, .lift child => pay fuel fun rest => spend rest child
  | _, _, fuel, .bind left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .score child => pay fuel fun rest => spend rest child
  | _, _, fuel, .normalize child => pay fuel fun rest => spend rest child
  | _, _, fuel, .sumCases first second third =>
      pay fuel fun rest =>
        ((spend rest first).bind fun rest => spend rest second).bind fun rest => spend rest third
  | _, _, fuel, .superpose _ child => pay fuel fun rest => spend rest child
  | _, _, fuel, .mem _ child => pay fuel fun rest => spend rest child
  | _, _, fuel, .vmap left right =>
      pay fuel fun rest => (spend rest left).bind fun rest => spend rest right
  | _, _, fuel, .thunk child => pay fuel fun rest => spend rest child
  | _, _, fuel, .force child => pay fuel fun rest => spend rest child
  | _, _, fuel, .recur child => pay fuel fun rest => spend rest child
termination_by structural _ _ _ phrase => phrase

arm_equations spend

/-- A fuel-spending step charges exactly `cost`: it returns the rest when the
fuel covers the cost, and nothing otherwise. -/
def Charges (step : Nat → Option Nat) (cost : Nat) : Prop :=
  ∀ fuel, step fuel = if cost ≤ fuel then some (fuel - cost) else none

theorem charges_some : Charges some 0 := by
  intro fuel
  rw [ite_eq_left (Nat.zero_le fuel), Nat.sub_zero]

theorem charges_pay {next : Nat → Option Nat} {cost : Nat} (charged : Charges next cost) :
    Charges (fun fuel => pay fuel next) (cost + 1) := by
  intro fuel
  cases fuel with
  | zero =>
      show none = _
      rw [ite_eq_right (by omega)]
  | succ rest =>
      show next rest = _
      rw [charged rest]
      by_cases covered : cost ≤ rest
      · rw [ite_eq_left covered, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right covered, ite_eq_right (by omega)]

theorem charges_bind {first second : Nat → Option Nat} {left right : Nat}
    (firstCharged : Charges first left) (secondCharged : Charges second right) :
    Charges (fun fuel => (first fuel).bind second) (left + right) := by
  intro fuel
  show (first fuel).bind second = _
  rw [firstCharged fuel]
  by_cases covered : left ≤ fuel
  · rw [ite_eq_left covered, Option.bind_some, secondCharged]
    by_cases rest : right ≤ fuel - left
    · rw [ite_eq_left rest, ite_eq_left (by omega)]
      congr 1
      omega
    · rw [ite_eq_right rest, ite_eq_right (by omega)]
  · rw [ite_eq_right covered, Option.bind_none, ite_eq_right (by omega)]

theorem spend_charges {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Charges (fun fuel => spend fuel phrase) phrase.size := by
  induction phrase <;>
    first
    | exact charges_pay charges_some
    | (apply charges_pay
       first
       | assumption
       | (apply charges_bind <;> first | assumption | (apply charges_bind <;> assumption)))

/-- Spending pays exactly the phrase's size, and refuses exactly when the fuel
is short of it. -/
theorem spend_eq {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (fuel : Nat) :
    spend fuel phrase = if phrase.size ≤ fuel then some (fuel - phrase.size) else none :=
  spend_charges phrase fuel

/-! ### Recognition -/

/-- What recognition can return at a judgment: a plan for code, and nothing
anywhere else. -/
def Candidate (context : Ctx) : (judgment : Judgment) → Phrase context judgment → Type
  | .code _ _, source => Plan source
  | _, _ => Empty

private def admittedOr {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Except Refusal (PLift (Pure phrase)) :=
  if pure : phrase.admitted = true then .ok ⟨pure⟩ else .error .impure

/-- The draw plan of a continuation beneath a Uniform draw, when the source is
that draw. -/
private def drawPlan? : {context : Ctx} → {left right : Grade} → {first ty : Ty} →
    (source : Code context left first) → (next : Code (first :: context) right ty) → Plan next →
      Option (Plan (Code.bind source next))
  | _, _, _, _, _, .prim .uniform .argsNil, _, tail => some (Plan.draw tail)
  | _, _, _, _, _, _, _, _ => none

private def recognizeAt : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Except Refusal (Candidate context judgment phrase)
  | _, .code _ _, .ret value => do
      let ⟨pure⟩ ← admittedOr value
      return Plan.ret pure
  | _, .code _ _, .score weight => do
      let ⟨pure⟩ ← admittedOr weight
      return Plan.score pure
  | _, .code _ _, .lift source => do
      let body : Plan source ← recognizeAt source
      return Plan.lift body
  | _, .code _ _, .bind source next => do
      let tail : Plan next ← recognizeAt next
      match drawPlan? source next tail with
      | some plan => return plan
      | none =>
          let head : Plan source ← recognizeAt source
          return Plan.bind head tail
  | _, .code _ _, .sumCases (.ite condition (.inl .unit) (.inr .unit)) onTrue onFalse => do
      let ⟨pure⟩ ← admittedOr condition
      let onTrue : Plan onTrue ← recognizeAt onTrue
      let onFalse : Plan onFalse ← recognizeAt onFalse
      return Plan.branch pure onTrue onFalse
  | _, .code _ _, .prim .uniform .argsNil => .error .continuous
  | _, .code _ _, .prim (.categorical _ _ _) _ => .error (.unsupported "categorical")
  | _, .code _ _, .realFn _ _ => .error .continuous
  | _, .code _ _, .sumCases _ _ _ => .error (.unsupported "branch on a sum value")
  | _, .code _ _, .normalize _ => .error (.unsupported "normalize")
  | _, .code _ _, .superpose _ _ => .error (.unsupported "superpose")
  | _, .code _ _, .mem _ _ => .error (.unsupported "mem")
  | _, .code _ _, .vmap _ _ => .error (.unsupported "vmap")
  | _, .code _ _, .force _ => .error (.unsupported "force")
  | _, .code _ _, .recur _ => .error (.unsupported "recursion")
  | _, _, _ => .error (.unsupported "value")
termination_by structural _ _ phrase => phrase

/-- Recognize the row plan of a program. -/
def recognize {context : Ctx} {grade : Grade} {ty : Ty} (source : Code context grade ty) :
    Except Refusal (Plan source) :=
  recognizeAt source

/-- Compile a program to its rows within the budgets: spend the fuel on the
source, recognize its plan, check the plan's figures, and only then build the
table. -/
def compile? (limits : Limits) {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Code context grade ty) : Except Refusal (Table context ty) :=
  match spend limits.fuel source with
  | none => .error (.fuel limits.fuel)
  | some _ =>
      match recognize source with
      | .error refusal => .error refusal
      | .ok plan =>
          match plan.checkedFigures limits with
          | .error refusal => .error refusal
          | .ok _ =>
              match plan.table with
              | some table => .ok table
              | none => .error .continuous

/-- A table the compiler returns satisfies the row relation at every outer
input. -/
@[trust_claim] theorem compile?_sound {limits : Limits} {context : Ctx} {grade : Grade} {ty : Ty}
    {source : Code context grade ty} {table : Table context ty}
    (compiled : compile? limits source = .ok table)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    RowsFor environment result source table := by
  unfold compile? at compiled
  split at compiled
  · cases compiled
  · split at compiled
    · cases compiled
    · rename_i plan _
      split at compiled
      · cases compiled
      · split at compiled
        · rename_i built
          cases compiled
          exact plan.sound built environment result
        · cases compiled

private theorem ok_of_toOption {ε α : Type} : {outcome : Except ε α} →
    (answered : outcome.toOption.isSome = true) → outcome = .ok (outcome.toOption.get answered)
  | .ok _, _ => rfl
  | .error _, answered => by cases answered

/-- The table the compiler returns, given that it returns one. -/
def table (limits : Limits) {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Code context grade ty) (answered : (compile? limits source).toOption.isSome = true) :
    Table context ty :=
  (compile? limits source).toOption.get answered

/-- The returned table's law at every outer input. -/
@[trust_claim] theorem table_sound (limits : Limits) {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Code context grade ty) (answered : (compile? limits source).toOption.isSome = true)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    RowsFor environment result source (table limits source answered) :=
  compile?_sound (ok_of_toOption answered) environment result

end RePPL.Ag.Rows
