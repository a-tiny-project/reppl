import RePPL.Ch.Semantics.PAP
import RePPL.Ch.Semantics.Interpretation
import Problib.Analysis.PAP.Gluing
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Every first-order deterministic numeric phrase is PAP.

The fragment is a predicate on the existing syntax. Its values are variables,
scalar and Boolean literals, the constant π, operation rows, and conditionals.
Its code returns such a value, calls a library function on one, includes a
probability grade in the s-finite one, or binds a numeric value for a
continuation of the same kind.
Every variable of the context has a numeric carrier, so an environment is read
off a real vector whose coordinates lie in the carriers' reals. The last
coordinate is the innermost variable.

A value's meaning is its evaluation, the function `Meaning.ret` makes a kernel
of. A code's meaning is any kernel the semantic graph derives for it, and here
that kernel is a Dirac mass at every environment. Either way the reading is PAP
on exactly the carriers' reals, in the sense of `Output.PAP`. A row is composed
with the representation of its operands. A conditional cuts the domain into its
condition's two c-analytic fibres and glues each branch's representation over
its fibre. A fibre may be empty, and then it is an empty piece of the glue.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real.FiniteVector (carrier is_open_univ pairVector)
open Problib.Analysis.Real.PowerSeries
open Problib.Analysis.PAP

/-! ### Carriers -/

namespace Scalar

/-- A carrier element stands for a real of its carrier's domain. -/
@[trust_claim] theorem toReal_domain {ty : Ty} (scalar : Scalar ty) (value : ty.denote base) :
    scalar.domain (scalar.toReal value) := by
  cases scalar with
  | real => exact True.intro
  | nnreal => exact Subtype.property value
  | positive => exact Subtype.property value
  | unitInterval => exact Subtype.property value

private theorem domain_of_eq {ty : Ty} (scalar : Scalar ty) {real : selection.Carrier}
    {value : ty.denote base} (equal : real = scalar.toReal value) : scalar.domain real :=
  equal ▸ scalar.toReal_domain value

/-- Reading back the real a carrier element stands for gives the element. -/
@[trust_claim] theorem ofReal_of_eq {ty : Ty} (scalar : Scalar ty) {real : selection.Carrier}
    {value : ty.denote base} (equal : real = scalar.toReal value)
    (member : scalar.domain real) : scalar.ofReal real member = value := by
  subst equal
  cases scalar <;> rfl

end Scalar

/-- A type is read as one output at most. -/
@[trust_claim] theorem Output.eq {ty : Ty} (first second : Output ty) : first = second := by
  cases first with
  | scalar first =>
      cases second with
      | scalar second => cases first <;> cases second <;> rfl
      | bool => cases first
  | bool =>
      cases second with
      | scalar second => cases second
      | bool => rfl

/-! ### Contexts of numeric variables -/

/-- A numeric carrier for every variable of a context. -/
def ScalarContext : Ctx → Type
  | [] => PUnit
  | ty :: context => Scalar ty × ScalarContext context

namespace ScalarContext

/-- The coordinates of a vector before its last one. -/
def front {dimension : Nat} (point : carrier (dimension + 1)) : carrier dimension :=
  fun index => point (Fin.castAdd 1 index)

/-- The vectors whose every coordinate lies in its variable's carrier. -/
def domain : {context : Ctx} → ScalarContext context → Set (carrier context.length)
  | [], _ => Set.univ
  | _ :: _, scalars => fun point =>
      domain scalars.2 (front point) ∧ scalars.1.domain (point (Fin.last _))

/-- The environment a vector of the domain stands for. -/
def environment : {context : Ctx} → (scalars : ScalarContext context) →
    (point : carrier context.length) → scalars.domain point → Env base context
  | [], _, _, _ => ()
  | _ :: _, scalars, point, member =>
      (scalars.1.ofReal (point (Fin.last _)) (And.right member),
        environment scalars.2 (front point) (And.left member))

private theorem domain_analytic_at : {context : Ctx} → (scalars : ScalarContext context) →
    {dimension : Nat} → (embed : Fin context.length → Fin dimension) →
    AnalyticSet (fun point : carrier dimension =>
      scalars.domain (fun index => point (embed index)))
  | [], _, dimension, _ => analytic_set_univ dimension
  | _ :: _, scalars, _, embed =>
      analytic_set_inter (domain_analytic_at scalars.2 (fun index => embed (Fin.castAdd 1 index)))
        (scalars.1.analytic_domain (embed (Fin.last _)))

/-- The domain is an analytic set: finitely many coordinate constraints. -/
@[trust_claim] theorem domain_analytic {context : Ctx} (scalars : ScalarContext context) :
    AnalyticSet scalars.domain :=
  domain_analytic_at scalars id

theorem environment_congr {context : Ctx} (scalars : ScalarContext context)
    {first second : carrier context.length} (equal : first = second)
    (firstMember : scalars.domain first) (secondMember : scalars.domain second) :
    scalars.environment first firstMember = scalars.environment second secondMember := by
  subst equal
  rfl

/-- A variable's carrier. -/
def lookup : {context : Ctx} → {ty : Ty} → ScalarContext context → Var context ty →
    Scalar ty
  | _, _, scalars, .head => scalars.1
  | _, _, scalars, .tail boundVar => lookup scalars.2 boundVar

/-- A variable's coordinate. -/
def coordinate : {context : Ctx} → {ty : Ty} → Var context ty → Fin context.length
  | _, _, .head => Fin.last _
  | _, _, .tail boundVar => Fin.castAdd 1 (coordinate boundVar)

/-- A variable reads its coordinate. -/
@[trust_claim] theorem lookup_get : {context : Ctx} → {ty : Ty} → (scalars : ScalarContext context) →
    (boundVar : Var context ty) → (point : carrier context.length) →
    (member : scalars.domain point) →
    (scalars.lookup boundVar).toReal (boundVar.get base (scalars.environment point member)) =
      point (coordinate boundVar)
  | _, _, scalars, .head, _, member => Scalar.toReal_ofReal scalars.1 _ (And.right member)
  | _, _, scalars, .tail boundVar, point, member =>
      lookup_get scalars.2 boundVar (front point) (And.left member)

theorem front_pairVector {dimension : Nat} (point : carrier dimension) (value : carrier 1) :
    front (pairVector point value) = point := by
  funext index
  simp only [front, pairVector, Fin.addCases_left]

theorem pairVector_last {dimension : Nat} (point : carrier dimension) (value : carrier 1) :
    pairVector point value (Fin.last dimension) = value 0 := by
  have last : Fin.last dimension = Fin.natAdd dimension (0 : Fin 1) := Fin.ext rfl
  rw [last]
  simp only [pairVector, Fin.addCases_right]

/-- Binding a value of the head carrier extends the environment by it. -/
@[trust_claim] theorem environment_extend {context : Ctx} {ty : Ty} (scalar : Scalar ty)
    (scalars : ScalarContext context) {point : carrier context.length}
    (member : scalars.domain point) {value : ty.denote base} {vector : carrier 1}
    (equal : vector 0 = scalar.toReal value)
    (extended : domain (context := ty :: context) (scalar, scalars) (pairVector point vector)) :
    environment (context := ty :: context) (scalar, scalars) (pairVector point vector) extended =
      (value, scalars.environment point member) :=
  Prod.ext (Scalar.ofReal_of_eq scalar ((pairVector_last point vector).trans equal) _)
    (environment_congr scalars (front_pairVector point vector) _ _)

end ScalarContext

/-! ### Readings -/

/-- A representation of a total map that reads a numeric result proves it PAP. -/
@[trust_claim] theorem Output.scalar_pap_of_representation {dimension : Nat} {ty : Ty} (target : Scalar ty)
    {domain : Set (carrier dimension)} (domainAnalytic : CAnalytic domain)
    {reading : (point : carrier dimension) → domain point → ty.denote base}
    {function : carrier dimension → carrier 1}
    (representation : PAPRepresentation domain function)
    (agrees : ∀ point member, function point = linePoint (target.toReal (reading point member))) :
    (Output.scalar target).PAP domain reading := by
  let map := PartialPAP.ofRepresentation domainAnalytic
    (fun point => linePoint (target.toReal (reading point.val point.property)))
    representation (fun point => (agrees point.val point.property).symm)
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-- A numeric PAP reading is read by a represented total map. -/
@[trust_claim] theorem Output.PAP.representation {dimension : Nat} {ty : Ty} {target : Scalar ty}
    {domain : Set (carrier dimension)}
    {reading : (point : carrier dimension) → domain point → ty.denote base}
    (pap : (Output.scalar target).PAP domain reading) :
    ∃ function : carrier dimension → carrier 1,
      Nonempty (PAPRepresentation domain function) ∧
        ∀ point member, function point = linePoint (target.toReal (reading point member)) := by
  obtain ⟨map, domainEq, values⟩ := pap
  subst domainEq
  exact ⟨map.totalize, ⟨map.representation⟩, values⟩

private theorem representation_of_iff {source target : Nat} {first second : Set (carrier source)}
    {function : carrier source → carrier target} (same : ∀ point, first point ↔ second point)
    (representation : PAPRepresentation first function) :
    Nonempty (PAPRepresentation second function) := by
  have equal : first = second := funext fun point => propext (same point)
  subst equal
  exact ⟨representation⟩

/-- The identity is one analytic piece on an analytic set. -/
theorem identity_representation {dimension : Nat} {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain) :
    Nonempty (PAPRepresentation domain (fun point => point)) :=
  ⟨PAPRepresentation.single (witness := fun point => point) domainAnalytic
    (is_open_univ dimension) (fun _ _ => True.intro)
    (fun coordinate => analytic_on_coordinate (is_open_univ dimension) coordinate)
    (fun _ _ => rfl)⟩

/-- Every map is represented on the empty set. -/
private theorem empty_representation {source target : Nat}
    (function : carrier source → carrier target) :
    Nonempty (PAPRepresentation Set.empty function) :=
  ⟨PAPRepresentation.single (witness := fun _ _ => zero) (analytic_set_empty source)
    (is_open_univ source) (fun _ member => False.elim member)
    (fun _ => analytic_on_constant (is_open_univ source) zero)
    (fun _ member => False.elim member)⟩

/-- A reading that factors through a row on a represented map is PAP where the
map lands in the row's domain. A numeric result composes the representations,
and a Boolean one pulls the row's fibres back. -/
@[trust_claim] theorem Output.PAP.comp {source middle : Nat} {ty : Ty} {output : Output ty}
    {rowDomain : Set (carrier middle)}
    {row : (point : carrier middle) → rowDomain point → ty.denote base}
    (rowPAP : output.PAP rowDomain row)
    {domain : Set (carrier source)} (domainAnalytic : CAnalytic domain)
    {inner : carrier source → carrier middle}
    (innerRepresentation : PAPRepresentation domain inner)
    (lands : ∀ point, domain point → rowDomain (inner point))
    {reading : (point : carrier source) → domain point → ty.denote base}
    (agrees : ∀ point member, reading point member = row (inner point) (lands point member)) :
    output.PAP domain reading := by
  cases output with
  | scalar target =>
      obtain ⟨function, ⟨rowRepresentation⟩, rowAgrees⟩ := rowPAP.representation
      obtain ⟨composed⟩ := representation_of_iff
        (fun point => ⟨And.left, fun member => ⟨member, lands point member⟩⟩)
        (innerRepresentation.comp rowRepresentation)
      refine Output.scalar_pap_of_representation target domainAnalytic composed ?_
      intro point member
      rw [agrees point member]
      exact rowAgrees (inner point) (lands point member)
  | bool =>
      obtain ⟨trueAnalytic, falseAnalytic⟩ := rowPAP
      constructor
      · refine c_analytic_congr (fun point => ?_)
          (pap_preimage_c_analytic innerRepresentation trueAnalytic)
        constructor
        · rintro ⟨member, _, holds⟩
          exact ⟨member, (agrees point member).trans holds⟩
        · rintro ⟨member, holds⟩
          exact ⟨member, lands point member, (agrees point member).symm.trans holds⟩
      · refine c_analytic_congr (fun point => ?_)
          (pap_preimage_c_analytic innerRepresentation falseAnalytic)
        constructor
        · rintro ⟨member, _, holds⟩
          exact ⟨member, (agrees point member).trans holds⟩
        · rintro ⟨member, holds⟩
          exact ⟨member, lands point member, (agrees point member).symm.trans holds⟩

/-- A constant numeric reading is one constant piece. -/
@[trust_claim] theorem constant_pap {dimension : Nat} {ty : Ty} (target : Scalar ty)
    {domain : Set (carrier dimension)} (domainAnalytic : AnalyticSet domain)
    (value : ty.denote base) :
    (Output.scalar target).PAP domain (fun _ _ => value) :=
  analytic_row_pap target domainAnalytic
    (analytic_on_constant (is_open_univ dimension) (target.toReal value)) (fun _ _ => rfl)

/-- A constant Boolean reading has the domain and the empty set as fibres. -/
@[trust_claim] theorem constant_bool_pap {dimension : Nat} {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain) (value : Bool) :
    Output.bool.PAP domain (fun _ _ => value) := by
  have whole : CAnalytic domain := c_analytic_of_analytic domainAnalytic
  have empty : CAnalytic (Set.empty : Set (carrier dimension)) :=
    c_analytic_of_analytic (analytic_set_empty dimension)
  have always (value : Bool) :
      CAnalytic (fun point => ∃ _ : domain point, value = value) :=
    c_analytic_congr (fun _ => ⟨fun member => ⟨member, rfl⟩, fun ⟨member, _⟩ => member⟩)
      whole
  have never {first second : Bool} (different : first ≠ second) :
      CAnalytic (fun point => ∃ _ : domain point, first = second) :=
    c_analytic_congr (fun _ => ⟨False.elim, fun ⟨_, same⟩ => different same⟩) empty
  cases value with
  | false => exact ⟨never Bool.false_ne_true, always false⟩
  | true => exact ⟨always true, never (fun same => Bool.false_ne_true same.symm)⟩

/-- The glued map of a conditional: the first branch's map where the condition
holds, and the second's elsewhere. -/
private noncomputable def conditional {source target : Nat} (domain : Set (carrier source))
    (condition : (point : carrier source) → domain point → Bool)
    (first second : carrier source → carrier target) (point : carrier source) :
    carrier target := by
  classical
  exact if member : domain point then
    (if condition point member = true then first point else second point) else first point

private theorem conditional_true {source target : Nat} {domain : Set (carrier source)}
    {condition : (point : carrier source) → domain point → Bool}
    {first second : carrier source → carrier target} {point : carrier source}
    (member : domain point) (holds : condition point member = true) :
    conditional domain condition first second point = first point := by
  simp only [conditional, dite_eq_left member, ite_eq_left holds]

private theorem conditional_false {source target : Nat} {domain : Set (carrier source)}
    {condition : (point : carrier source) → domain point → Bool}
    {first second : carrier source → carrier target} {point : carrier source}
    (member : domain point) (fails : condition point member = false) :
    conditional domain condition first second point = second point := by
  simp only [conditional, dite_eq_left member, fails]
  rfl

/-- The pieces of a conditional's domain: the true fibre, the false fibre, and
nothing else. Either fibre may be empty. -/
private def conditionalPieces {source : Nat} (domain : Set (carrier source))
    (condition : (point : carrier source) → domain point → Bool) :
    Nat → Set (carrier source)
  | 0 => fun point => ∃ member : domain point, condition point member = true
  | 1 => fun point => ∃ member : domain point, condition point member = false
  | _ + 2 => Set.empty

private theorem conditionalPieces_pairwise {source : Nat} (domain : Set (carrier source))
    (condition : (point : carrier source) → domain point → Bool) :
    Set.PairwiseDisjoint (conditionalPieces domain condition) := by
  intro first second different point inFirst inSecond
  rcases first with _ | _ | first <;> rcases second with _ | _ | second
  · exact different rfl
  · obtain ⟨_, holds⟩ := inFirst
    obtain ⟨_, fails⟩ := inSecond
    exact Bool.false_ne_true (fails.symm.trans holds)
  · exact inSecond
  · obtain ⟨_, fails⟩ := inFirst
    obtain ⟨_, holds⟩ := inSecond
    exact Bool.false_ne_true (fails.symm.trans holds)
  · exact different rfl
  · exact inSecond
  all_goals exact inFirst

private theorem conditionalPieces_cover {source : Nat} (domain : Set (carrier source))
    (condition : (point : carrier source) → domain point → Bool) (point : carrier source) :
    Set.iUnion (conditionalPieces domain condition) point ↔ domain point := by
  constructor
  · rintro ⟨index, inPiece⟩
    rcases index with _ | _ | index
    · exact inPiece.1
    · exact inPiece.1
    · exact False.elim inPiece
  · intro member
    cases holds : condition point member with
    | true => exact ⟨0, member, holds⟩
    | false => exact ⟨1, member, holds⟩

/-- A conditional is PAP where its condition and both branches are. The domain
is cut by the condition's two c-analytic fibres, and each branch is restricted
to its fibre. A numeric result glues the two restricted representations. An
empty fibre is one empty piece of the glue. A Boolean result's fibres are the
unions of the condition's fibres cut by the branches'. -/
@[trust_claim] theorem Output.PAP.cond {dimension : Nat} {ty : Ty} {output : Output ty}
    {domain : Set (carrier dimension)} (domainAnalytic : AnalyticSet domain)
    {condition : (point : carrier dimension) → domain point → Bool}
    {first second reading : (point : carrier dimension) → domain point → ty.denote base}
    (conditionPAP : Output.bool.PAP domain condition)
    (firstPAP : output.PAP domain first) (secondPAP : output.PAP domain second)
    (whenTrue : ∀ point member, condition point member = true →
      reading point member = first point member)
    (whenFalse : ∀ point member, condition point member = false →
      reading point member = second point member) :
    output.PAP domain reading := by
  obtain ⟨trueAnalytic, falseAnalytic⟩ := conditionPAP
  cases output with
  | scalar target =>
      obtain ⟨firstFunction, ⟨firstRepresentation⟩, firstAgrees⟩ := firstPAP.representation
      obtain ⟨secondFunction, ⟨secondRepresentation⟩, secondAgrees⟩ :=
        secondPAP.representation
      let pieces := conditionalPieces domain condition
      let functions : Nat → carrier dimension → carrier 1
        | 0 => firstFunction
        | 1 => secondFunction
        | _ + 2 => firstFunction
      obtain ⟨onTrue⟩ := representation_of_iff
        (second := pieces 0) (fun point => ⟨And.right, fun inside => ⟨inside.1, inside⟩⟩)
        (firstRepresentation.restrict trueAnalytic)
      obtain ⟨onFalse⟩ := representation_of_iff
        (second := pieces 1) (fun point => ⟨And.right, fun inside => ⟨inside.1, inside⟩⟩)
        (secondRepresentation.restrict falseAnalytic)
      obtain ⟨onNothing⟩ := empty_representation (source := dimension) firstFunction
      let representations : ∀ index, PAPRepresentation (pieces index) (functions index)
        | 0 => onTrue
        | 1 => onFalse
        | _ + 2 => onNothing
      have glued := PAPRepresentation.glue representations
        (conditionalPieces_pairwise domain condition)
        (conditional domain condition firstFunction secondFunction) (by
          intro index point inPiece
          rcases index with _ | _ | index
          · obtain ⟨member, holds⟩ := inPiece
            exact conditional_true member holds
          · obtain ⟨member, fails⟩ := inPiece
            exact conditional_false member fails
          · exact False.elim inPiece)
      obtain ⟨onDomain⟩ :=
        representation_of_iff (conditionalPieces_cover domain condition) glued
      refine Output.scalar_pap_of_representation target (c_analytic_of_analytic domainAnalytic)
        onDomain ?_
      intro point member
      cases holds : condition point member with
      | true =>
          rw [conditional_true member holds, whenTrue point member holds]
          exact firstAgrees point member
      | false =>
          rw [conditional_false member holds, whenFalse point member holds]
          exact secondAgrees point member
  | bool =>
      obtain ⟨firstTrue, firstFalse⟩ := firstPAP
      obtain ⟨secondTrue, secondFalse⟩ := secondPAP
      have fibre (value : Bool)
          (firstFibre : CAnalytic (fun point => ∃ member, first point member = value))
          (secondFibre : CAnalytic (fun point => ∃ member, second point member = value)) :
          CAnalytic (fun point => ∃ member, reading point member = value) := by
        let halves : Nat → Set (carrier dimension) := twoValues
          (Set.inter (fun point => ∃ member, condition point member = true)
            (fun point => ∃ member, first point member = value))
          (Set.inter (fun point => ∃ member, condition point member = false)
            (fun point => ∃ member, second point member = value))
        refine c_analytic_congr (first := Set.iUnion halves) (fun point => ?_)
          (c_analytic_iUnion (fun index => ?_))
        · constructor
          · rintro ⟨index, inHalf⟩
            rcases index with _ | _ | index
            · obtain ⟨⟨member, holds⟩, _, reads⟩ := inHalf
              exact ⟨member, (whenTrue point member holds).trans reads⟩
            · obtain ⟨⟨member, fails⟩, _, reads⟩ := inHalf
              exact ⟨member, (whenFalse point member fails).trans reads⟩
            · obtain ⟨⟨member, holds⟩, _, reads⟩ := inHalf
              exact ⟨member, (whenTrue point member holds).trans reads⟩
          · rintro ⟨member, reads⟩
            cases holds : condition point member with
            | true =>
                exact ⟨0, ⟨member, holds⟩, member,
                  (whenTrue point member holds).symm.trans reads⟩
            | false =>
                exact ⟨1, ⟨member, holds⟩, member,
                  (whenFalse point member holds).symm.trans reads⟩
        · rcases index with _ | _ | index
          · exact c_analytic_inter trueAnalytic firstFibre
          · exact c_analytic_inter falseAnalytic secondFibre
          · exact c_analytic_inter trueAnalytic firstFibre
      exact ⟨fibre true firstTrue secondTrue, fibre false firstFalse secondFalse⟩

/-! ### The fragment -/

/-- The first-order deterministic numeric fragment. Its values are variables,
scalar and Boolean literals, the constant π, operation rows, and conditionals.
Its code returns such a value, calls a library function on one, includes a
probability grade, or binds a value of a numeric carrier. The logarithm of a
positive is in it, because ADEV differentiates the logarithm on the positive
reals. Φ is not: its result is a probability, which carries no tangent, as
`log Γ`'s dual carries none. -/
@[trust_claim] def _root_.RePPL.Ch.Phrase.NumericFragment :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, _, .var _ => True
  | _, _, .bool _ => True
  | _, _, .real _ => True
  | _, _, .nnrat _ => True
  | _, _, .positive _ => True
  | _, _, .interval _ => True
  | _, _, .nullary _ => True
  | _, _, .unary .natToReal _ => False
  | _, _, .unary .natFloor _ => False
  | _, _, .unary .lgamma _ => False
  | _, _, .unary .normalCdf _ => False
  | _, _, .unary .toPositive _ => False
  | _, _, .unary _ operand => operand.NumericFragment
  | _, _, .binary .natEq _ _ | _, _, .binary .natAdd _ _ | _, _, .binary .natSub _ _
  | _, _, .binary .natLt _ _ => False
  | _, _, .binary _ left right => left.NumericFragment ∧ right.NumericFragment
  | _, _, .ite condition left right =>
      condition.NumericFragment ∧ left.NumericFragment ∧ right.NumericFragment
  | _, _, .ret value => value.NumericFragment
  | _, _, .realFn _ argument => argument.NumericFragment
  | _, _, .lift source => source.NumericFragment
  | _, _, .bind (first := first) source continuation =>
      Nonempty (Scalar first) ∧ source.NumericFragment ∧ continuation.NumericFragment
  | _, _, _ => False
termination_by structural _ _ phrase => phrase

/-- A unary row in the fragment has its operand in the fragment. -/
theorem _root_.RePPL.Ch.Phrase.NumericFragment.operand {context : Ctx} {argument result : Ty}
    {op : UnaryOp argument result} {operand : context ⊢ argument} :
    (Phrase.unary op operand).NumericFragment → operand.NumericFragment := by
  cases op <;> first | exact False.elim | exact id

/-- A unary row in the fragment reads a real carrier. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.NumericFragment.unary_numeric
    {context : Ctx} {argument result : Ty} {op : UnaryOp argument result}
    {operand : context ⊢ argument} :
    (Phrase.unary op operand).NumericFragment → op.Numeric := by
  cases op <;> first | exact False.elim | exact fun _ => trivial

/-- A binary row in the fragment has both operands in the fragment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.NumericFragment.binary_parts {context : Ctx}
    {left right result : Ty} {op : BinaryOp left right result} {leftOperand : context ⊢ left}
    {rightOperand : context ⊢ right} :
    (Phrase.binary op leftOperand rightOperand).NumericFragment →
      leftOperand.NumericFragment ∧ rightOperand.NumericFragment := by
  cases op <;> first | exact False.elim | exact id

/-- A binary row in the fragment reads its operands through real carriers. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.NumericFragment.binary_numeric {context : Ctx}
    {left right result : Ty} {op : BinaryOp left right result} {leftOperand : context ⊢ left}
    {rightOperand : context ⊢ right} :
    (Phrase.binary op leftOperand rightOperand).NumericFragment → op.Numeric := by
  cases op <;> first | exact False.elim | exact fun _ => trivial

/-- Renaming keeps a phrase in the fragment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.NumericFragment.rename {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) : phrase.NumericFragment →
      ∀ {target : Ctx} (rename : Renaming source target),
        (phrase.rename rename).NumericFragment := by
  induction phrase with
  | var | bool | real | nnrat | positive | interval | nullary =>
      intro _ _ _
      trivial
  | unary op _ operandFragment =>
      intro fragment _ rename
      cases op <;> first | exact fragment.elim | exact operandFragment fragment rename
  | binary op _ _ leftFragment rightFragment =>
      intro fragment _ rename
      cases op <;> first | exact fragment.elim |
        exact ⟨leftFragment fragment.1 rename, rightFragment fragment.2 rename⟩
  | ite _ _ _ conditionFragment leftFragment rightFragment =>
      intro fragment _ rename
      exact ⟨conditionFragment fragment.1 rename, leftFragment fragment.2.1 rename,
        rightFragment fragment.2.2 rename⟩
  | ret _ valueFragment =>
      intro fragment _ rename
      exact valueFragment fragment rename
  | realFn _ _ argumentFragment =>
      intro fragment _ rename
      exact argumentFragment fragment rename
  | lift _ sourceFragment =>
      intro fragment _ rename
      exact sourceFragment fragment rename
  | bind _ _ sourceFragment continuationFragment =>
      intro fragment _ rename
      exact ⟨fragment.1, sourceFragment fragment.2.1 rename,
        continuationFragment fragment.2.2 rename.lift⟩
  | _ =>
      intro fragment
      exact False.elim fragment

/-- Substituting fragment values keeps a phrase in the fragment. With
`Substitution.single`, a let of a fragment value stays in it. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.NumericFragment.subst {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) : phrase.NumericFragment →
      ∀ {target : Ctx} (substitution : Substitution source target),
        (∀ {ty : Ty} (boundVar : Var source ty), (substitution boundVar).NumericFragment) →
        (phrase.subst substitution).NumericFragment := by
  induction phrase with
  | var boundVar =>
      intro _ _ _ images
      exact images boundVar
  | bool | real | nnrat | positive | interval | nullary =>
      intro _ _ _ _
      trivial
  | unary op _ operandFragment =>
      intro fragment _ substitution images
      cases op <;>
        first | exact fragment.elim | exact operandFragment fragment substitution images
  | binary op _ _ leftFragment rightFragment =>
      intro fragment _ substitution images
      cases op <;> first | exact fragment.elim |
        exact ⟨leftFragment fragment.1 substitution images,
          rightFragment fragment.2 substitution images⟩
  | ite _ _ _ conditionFragment leftFragment rightFragment =>
      intro fragment _ substitution images
      exact ⟨conditionFragment fragment.1 substitution images,
        leftFragment fragment.2.1 substitution images,
        rightFragment fragment.2.2 substitution images⟩
  | ret _ valueFragment =>
      intro fragment _ substitution images
      exact valueFragment fragment substitution images
  | realFn _ _ argumentFragment =>
      intro fragment _ substitution images
      exact argumentFragment fragment substitution images
  | lift _ sourceFragment =>
      intro fragment _ substitution images
      exact sourceFragment fragment substitution images
  | bind _ _ sourceFragment continuationFragment =>
      intro fragment _ substitution images
      refine ⟨fragment.1, sourceFragment fragment.2.1 substitution images,
        continuationFragment fragment.2.2 substitution.lift fun boundVar => ?_⟩
      cases boundVar with
      | head => trivial
      | tail boundVar => exact Phrase.NumericFragment.rename _ (images boundVar) _
  | _ =>
      intro fragment
      exact False.elim fragment

/-- What the fragment's theorem states at each judgment. A value's evaluation
is PAP on the context's reals. A code's derived kernel is a Dirac mass at a
reading that is PAP there. -/
def FragmentPAP {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .val ty, phrase =>
      ∀ (scalars : ScalarContext context) (pure : Pure phrase) (output : Output ty),
        output.PAP scalars.domain
          (fun point member => phrase.eval base pure (scalars.environment point member))
  | .code grade ty, phrase => ∀ (scalars : ScalarContext context)
      (environment : FirstOrderContext context) (result : FirstOrder ty)
      (meaning : Meaning environment result grade),
      Derivation.graph phrase environment result meaning → ∀ output : Output ty,
      ∃ reading : (point : carrier context.length) → scalars.domain point → ty.denote base,
        output.PAP scalars.domain reading ∧ ∀ point member,
          meaning.kernel (scalars.environment point member) =
            Measure.dirac result.space (reading point member)
  | .args _, _ => True

@[trust_claim] theorem fragment_pap {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    phrase.NumericFragment → FragmentPAP phrase := by
  induction phrase with
  | var boundVar =>
      intro _ scalars pure output
      rw [Output.eq output (.scalar (scalars.lookup boundVar))]
      exact analytic_row_pap _ scalars.domain_analytic
        (analytic_on_coordinate (is_open_univ _) (ScalarContext.coordinate boundVar))
        (fun point member => scalars.lookup_get boundVar point member)
  | bool value =>
      intro _ scalars pure output
      rw [Output.eq output .bool]
      exact constant_bool_pap scalars.domain_analytic value
  | real value =>
      intro _ scalars pure output
      rw [Output.eq output (.scalar .real)]
      exact constant_pap .real scalars.domain_analytic _
  | nnrat value =>
      intro _ scalars pure output
      rw [Output.eq output (.scalar .nnreal)]
      exact constant_pap .nnreal scalars.domain_analytic _
  | positive value =>
      intro _ scalars pure output
      rw [Output.eq output (.scalar .positive)]
      exact constant_pap .positive scalars.domain_analytic _
  | interval value =>
      intro _ scalars pure output
      rw [Output.eq output (.scalar .unitInterval)]
      exact constant_pap .unitInterval scalars.domain_analytic _
  | nullary op =>
      intro _ scalars pure output
      cases op
      rw [Output.eq output (.scalar .positive)]
      exact constant_pap .positive scalars.domain_analytic _
  | unary op operand operandPAP =>
      intro fragment scalars pure output
      obtain ⟨function, ⟨representation⟩, agrees⟩ :=
        (operandPAP fragment.operand scalars pure (.scalar (op.operandScalar fragment.unary_numeric))).representation
      rw [Output.eq output (op.output fragment.unary_numeric)]
      exact Output.PAP.comp (op.pap fragment.unary_numeric) (c_analytic_of_analytic scalars.domain_analytic)
        representation
        (fun point member => Scalar.domain_of_eq _ (congrFun (agrees point member) 0))
        (fun point member => congrArg (op.eval base)
          (Scalar.ofReal_of_eq _ (congrFun (agrees point member) 0) _).symm)
  | binary op left right leftPAP rightPAP =>
      intro fragment scalars pure output
      have numeric := fragment.binary_numeric
      obtain ⟨leftFunction, ⟨leftRepresentation⟩, leftAgrees⟩ :=
        (leftPAP fragment.binary_parts.1 scalars (Pure.left pure)
          (.scalar (op.leftScalar numeric))).representation
      obtain ⟨rightFunction, ⟨rightRepresentation⟩, rightAgrees⟩ :=
        (rightPAP fragment.binary_parts.2 scalars (Pure.right pure)
          (.scalar (op.rightScalar numeric))).representation
      obtain ⟨paired⟩ := representation_of_iff
        (fun point => ⟨And.left, fun member => ⟨member, member⟩⟩)
        (leftRepresentation.pair rightRepresentation)
      rw [Output.eq output (op.output numeric)]
      exact Output.PAP.comp (middle := 2) (op.pap numeric)
        (c_analytic_of_analytic scalars.domain_analytic) paired
        (fun point member =>
          ⟨Scalar.domain_of_eq _ (congrFun (leftAgrees point member) 0),
            Scalar.domain_of_eq _ (congrFun (rightAgrees point member) 0)⟩)
        (fun point member => (congr (congrArg (op.eval base)
          (Scalar.ofReal_of_eq _ (congrFun (leftAgrees point member) 0) _))
          (Scalar.ofReal_of_eq _ (congrFun (rightAgrees point member) 0) _)).symm)
  | ite condition left right conditionPAP leftPAP rightPAP =>
      intro fragment scalars pure output
      refine Output.PAP.cond scalars.domain_analytic
        (conditionPAP fragment.1 scalars (Pure.left pure) .bool)
        (leftPAP fragment.2.1 scalars (Pure.left (Pure.right pure)) output)
        (rightPAP fragment.2.2 scalars (Pure.right (Pure.right pure)) output) ?_ ?_
      · intro point member holds
        simp only [Phrase.eval]
        rw [holds]
      · intro point member fails
        simp only [Phrase.eval]
        rw [fails]
  | ret value valuePAP =>
      intro fragment scalars environment result meaning derivation output
      obtain ⟨pure, measurable, kernelEq⟩ := derivation
      refine ⟨fun point member => value.eval base pure (scalars.environment point member),
        valuePAP fragment scalars pure output, fun point member => ?_⟩
      rw [kernelEq]
      rfl
  | realFn function argument argumentPAP =>
      intro fragment scalars environment result meaning derivation output
      obtain ⟨pure, measurable, kernelEq⟩ := derivation
      obtain ⟨argumentFunction, ⟨representation⟩, agrees⟩ :=
        (argumentPAP fragment scalars pure (.scalar .real)).representation
      rw [Output.eq output (.scalar .real)]
      refine ⟨fun point member =>
          realFunction function (argument.eval base pure (scalars.environment point member)),
        Output.PAP.comp (RealFunction.pap function)
          (c_analytic_of_analytic scalars.domain_analytic) representation
          (fun _ _ => True.intro)
          (fun point member => congrArg (realFunction function)
            (Scalar.ofReal_of_eq _ (congrFun (agrees point member) 0) _).symm),
        fun point member => ?_⟩
      rw [kernelEq]
      rfl
  | lift source sourcePAP =>
      intro fragment scalars environment result meaning derivation output
      obtain ⟨sourceMeaning, sourceDerivation, kernelEq⟩ := derivation
      obtain ⟨reading, pap, kernel⟩ :=
        sourcePAP fragment scalars environment result sourceMeaning sourceDerivation output
      exact ⟨reading, pap, fun point member => by rw [kernelEq]; exact kernel point member⟩
  | bind source continuation sourcePAP continuationPAP =>
      intro fragment scalars environment result meaning derivation output
      obtain ⟨⟨scalar⟩, sourceFragment, continuationFragment⟩ := fragment
      obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation,
        continuationDerivation, kernelEq⟩ := derivation
      obtain ⟨sourceReading, sourceReadingPAP, sourceKernel⟩ :=
        sourcePAP sourceFragment scalars environment firstType sourceMeaning sourceDerivation
          (.scalar scalar)
      obtain ⟨sourceFunction, ⟨sourceRepresentation⟩, sourceAgrees⟩ :=
        sourceReadingPAP.representation
      obtain ⟨continuationReading, continuationReadingPAP, continuationKernel⟩ :=
        continuationPAP continuationFragment (scalar, scalars)
          (FirstOrderContext.cons firstType environment) result continuationMeaning
          continuationDerivation output
      obtain ⟨identity⟩ := identity_representation scalars.domain_analytic
      obtain ⟨extended⟩ := representation_of_iff
        (fun point => ⟨And.left, fun member => ⟨member, member⟩⟩)
        (identity.pair sourceRepresentation)
      have lands (point : carrier _) (member : scalars.domain point) :
          ScalarContext.domain (context := _ :: _) (scalar, scalars)
            (pairVector point (sourceFunction point)) := by
        refine ⟨?_, ?_⟩
        · show scalars.domain (ScalarContext.front (pairVector point (sourceFunction point)))
          rw [ScalarContext.front_pairVector]
          exact member
        · show scalar.domain (pairVector point (sourceFunction point) (Fin.last _))
          rw [ScalarContext.pairVector_last]
          exact Scalar.domain_of_eq _ (congrFun (sourceAgrees point member) 0)
      refine ⟨fun point member =>
          continuationReading (pairVector point (sourceFunction point)) (lands point member),
        Output.PAP.comp continuationReadingPAP (c_analytic_of_analytic scalars.domain_analytic)
          extended lands (fun _ _ => rfl),
        fun point member => ?_⟩
      rw [kernelEq, Meaning.bind_apply, sourceKernel point member, Measure.dirac_bind,
        Kernel.precomp_apply,
        ← ScalarContext.environment_extend scalar scalars member
          (congrFun (sourceAgrees point member) 0) (lands point member)]
      exact continuationKernel _ _
  | _ =>
      intro fragment
      exact False.elim fragment

/-- Every first-order deterministic numeric value is PAP on the reals of its
context's carriers, read through the evaluation `Meaning.ret` makes a kernel of. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.value_pap {context : Ctx} {ty : Ty}
    (scalars : ScalarContext context) (value : context ⊢ ty)
    (fragment : value.NumericFragment) (pure : Pure value) (output : Output ty) :
    output.PAP scalars.domain
      (fun point member => value.eval base pure (scalars.environment point member)) :=
  fragment_pap value fragment scalars pure output

/-- Every first-order deterministic numeric code denotes a partial PAP map:
every kernel the semantic graph derives for it is, at the environment of each
point of its context's reals, the Dirac mass at a reading that is PAP there. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.code_pap {context : Ctx} {grade : Grade} {ty : Ty}
    (scalars : ScalarContext context) (source : Code context grade ty)
    (fragment : source.NumericFragment) {environment : FirstOrderContext context}
    {result : FirstOrder ty} {meaning : Meaning environment result grade}
    (derivation : Derivation source meaning) (output : Output ty) :
    ∃ reading : (point : carrier context.length) → scalars.domain point → ty.denote base,
      output.PAP scalars.domain reading ∧ ∀ point member,
        meaning.kernel (scalars.environment point member) =
          Measure.dirac result.space (reading point member) :=
  fragment_pap source fragment scalars environment result meaning derivation output

end RePPL.Ch.Semantics
