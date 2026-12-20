module

public import RePPL.Ch.Syntax.FirstOrder
public meta import Lean.Elab.Tactic.Basic
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.FirstOrderDecision

mutual
/-- Decide a first-order carrier from a Church type. -/
@[trust_claim] def firstOrder? : (ty : Type.Ty) → Option (PLift (FirstOrder ty))
  | .unit => some ⟨.unit⟩
  | .bool => some ⟨.bool⟩
  | .atom => some ⟨.atom⟩
  | .nat => some ⟨.nat⟩
  | .real domain => some ⟨.real domain⟩
  | .index shape => some ⟨.index shape⟩
  | .product left right =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType => some ⟨.product leftType.down rightType.down⟩
      | _, _ => none
  | .sum left right =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType => some ⟨.sum leftType.down rightType.down⟩
      | _, _ => none
  | .tensor shape element =>
      match firstOrder? element with
      | some elementType => some ⟨.tensor shape elementType.down⟩
      | none => none
  | .arrow key result =>
      match Core.Key.infer key, firstOrder? result with
      | some evidence, some resultType => some ⟨.memo evidence resultType.down⟩
      | _, _ => none
  | .thunk _ _ => none
  | .data _ fields sort => (fieldsFirstOrder? fields).map fun evidence => ⟨.data sort evidence.down⟩
/-- Decide that every field of a declaration is first order. -/
@[trust_claim] def fieldsFirstOrder? :
    {children : Type.Children} →
      (fields : Type.Fields children) →
      Option (PLift (FirstOrder.FirstOrderFields fields))
  | _, .nil => some ⟨.nil⟩
  | _, .cons head tail =>
      match fieldListFirstOrder? head, fieldsFirstOrder? tail with
      | some first, some second => some ⟨.cons first.down second.down⟩
      | _, _ => none
/-- Decide that every constructor's field is first order. -/
@[trust_claim] def fieldListFirstOrder? :
    {ctors : List (List Nat)} →
      (fields : Type.FieldList ctors) →
      Option (PLift (FirstOrder.FirstOrderFieldList fields))
  | _, .nil => some ⟨.nil⟩
  | _, .cons field tail =>
      match firstOrder? field, fieldListFirstOrder? tail with
      | some first, some second => some ⟨.cons first.down second.down⟩
      | _, _ => none
end

mutual
/-- Every given first-order carrier is found by the decision. -/
@[trust_claim] theorem firstOrder?_eq :
    {ty : Type.Ty} → (evidence : FirstOrder ty) → firstOrder? ty = some ⟨evidence⟩
  | _, .unit => rfl
  | _, .bool => rfl
  | _, .atom => rfl
  | _, .nat => rfl
  | _, .real _ => rfl
  | _, .index _ => rfl
  | _, .memo key result => by simp only [firstOrder?, Core.Key.infer_eq key, firstOrder?_eq result]
  | _, .product left right => by simp only [firstOrder?, firstOrder?_eq left, firstOrder?_eq right]
  | _, .sum left right => by simp only [firstOrder?, firstOrder?_eq left, firstOrder?_eq right]
  | _, .tensor _ element => by simp only [firstOrder?, firstOrder?_eq element]
  | _, .data _ evidence => by
      simp only [firstOrder?, fieldsFirstOrder?_eq evidence, Option.map_some]
/-- Every first-order declaration is found by the decision. -/
@[trust_claim] theorem fieldsFirstOrder?_eq :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      (evidence : FirstOrder.FirstOrderFields fields) →
      fieldsFirstOrder? fields = some ⟨evidence⟩
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
      simp only [fieldsFirstOrder?, fieldListFirstOrder?_eq head, fieldsFirstOrder?_eq tail]
/-- Every first-order constructor list is found by the decision. -/
@[trust_claim] theorem fieldListFirstOrder?_eq :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      (evidence : FirstOrder.FirstOrderFieldList fields) →
      fieldListFirstOrder? fields = some ⟨evidence⟩
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
      simp only [fieldListFirstOrder?, firstOrder?_eq head, fieldListFirstOrder?_eq tail]
end

/-- First-order evidence read off `firstOrder?`. At a concrete type `rfl`
supplies the premise, which is how a request that needs the carrier reads it. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.of_isSome {ty : Type.Ty}
    (has : (firstOrder? ty).isSome = true) : FirstOrder ty :=
  ((firstOrder? ty).get has).down

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.FirstOrder.witness {ty : Type.Ty}
    (evidence : FirstOrder ty) : FirstOrder ty :=
  evidence

open Lean Meta Elab Tactic in
mutual

private meta partial def buildFirstOrder? (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.consumeMData
  match ty.getAppFnArgs with
  | (``Type.Ty.unit, #[]) => return some (mkConst ``FirstOrder.unit)
  | (``Type.Ty.bool, #[]) => return some (mkConst ``FirstOrder.bool)
  | (``Type.Ty.atom, #[]) => return some (mkConst ``FirstOrder.atom)
  | (``Type.Ty.nat, #[]) => return some (mkConst ``FirstOrder.nat)
  | (``Type.Ty.real, #[domain]) => return some (mkApp (mkConst ``FirstOrder.real) domain)
  | (``Type.Ty.index, #[shape]) => return some (mkApp (mkConst ``FirstOrder.index) shape)
  | (``Type.Ty.product, #[left, right]) =>
      let some hL ← buildFirstOrder? left | return none
      let some hR ← buildFirstOrder? right | return none
      return some (mkApp4 (mkConst ``FirstOrder.product) left right hL hR)
  | (``Type.Ty.sum, #[left, right]) =>
      let some hL ← buildFirstOrder? left | return none
      let some hR ← buildFirstOrder? right | return none
      return some (mkApp4 (mkConst ``FirstOrder.sum) left right hL hR)
  | (``Type.Ty.tensor, #[shape, elem]) =>
      let some hE ← buildFirstOrder? elem | return none
      return some (mkApp3 (mkConst ``FirstOrder.tensor) shape elem hE)
  | (``Type.Ty.list, #[elem]) =>
      let some hE ← buildFirstOrder? elem | return none
      return some (mkApp2 (mkConst ``FirstOrder.list) elem hE)
  | (``Type.Ty.data, #[children, fields, sort]) =>
      let some hF ← buildFirstOrderFields? fields | return none
      return some (mkApp4 (mkConst ``FirstOrder.data) children fields sort hF)
  | _ =>
      if let some unfolded ← unfoldDefinition? ty then
        buildFirstOrder? unfolded.headBeta
      else
        let ty' ← whnfR ty
        if ty' != ty then buildFirstOrder? ty' else return none

private meta partial def buildFirstOrderFields? (fields : Expr) : MetaM (Option Expr) := do
  let fields := fields.consumeMData
  match fields.getAppFnArgs with
  | (``Type.Fields.nil, #[]) => return some (mkConst ``FirstOrder.FirstOrderFields.nil)
  | (``Type.Fields.cons, #[ctors, rest, head, tail]) =>
      let some hH ← buildFirstOrderFieldList? head | return none
      let some hT ← buildFirstOrderFields? tail | return none
      return some (mkAppN (mkConst ``FirstOrder.FirstOrderFields.cons) #[ctors, rest, head, tail, hH, hT])
  | _ =>
      if let some unfolded ← unfoldDefinition? fields then
        buildFirstOrderFields? unfolded.headBeta
      else
        let fields' ← whnfR fields
        if fields' != fields then buildFirstOrderFields? fields' else return none

private meta partial def buildFirstOrderFieldList? (fields : Expr) : MetaM (Option Expr) := do
  let fields := fields.consumeMData
  match fields.getAppFnArgs with
  | (``Type.FieldList.nil, #[]) => return some (mkConst ``FirstOrder.FirstOrderFieldList.nil)
  | (``Type.FieldList.cons, #[children, rest, field, tail]) =>
      let some hF ← buildFirstOrder? field | return none
      let some hT ← buildFirstOrderFieldList? tail | return none
      return some (mkAppN (mkConst ``FirstOrder.FirstOrderFieldList.cons) #[children, rest, field, tail, hF, hT])
  | _ =>
      if let some unfolded ← unfoldDefinition? fields then
        buildFirstOrderFieldList? unfolded.headBeta
      else
        let fields' ← whnfR fields
        if fields' != fields then buildFirstOrderFieldList? fields' else return none

end

/-- Close `FirstOrder ty` at a concrete type, constructing structural evidence directly
without kernel reduction of `firstOrder?`, falling back to `FirstOrder.of_isSome rfl`. -/
syntax (name := firstOrderTactic) "first_order" : tactic

open Lean Meta Elab Tactic in
@[tactic firstOrderTactic] meta def evalFirstOrder : Tactic := fun _ => do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  if target.isAppOfArity ``RePPL.Ch.Syntax.FirstOrder 1 then
    let ty := target.appArg!
    if let some proof ← buildFirstOrder? ty then
      let proof := if proof.isApp then proof else mkApp2 (mkConst ``FirstOrder.witness) ty proof
      goal.assign proof
      replaceMainGoal []
      return
  evalTactic (← `(tactic| exact RePPL.Ch.Syntax.FirstOrder.of_isSome rfl))

/-- Close a `FirstOrderContext` at concrete types: `first_order` at each. -/
macro "first_order_context" : tactic =>
  `(tactic| repeat first | exact True.intro | refine ⟨by first_order, ?_⟩)

/-! ### Option application

Applying an absent function, or a function to an absent argument, is absent.
Partial renamings read through these when a binder cannot be dropped.
-/

end RePPL.Ch.Syntax.FirstOrderDecision

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
