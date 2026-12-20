module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.PAP.Fragment
public import RePPL.Ch.Meaning.Reading.LawOn
import RePPL.Ch.Meaning.Reading.Adequacy
public import RePPL.Ch.Surface.Derived.Bool
public import Probability.Analysis.PAP.Gluing
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

/-! Every first-order deterministic numeric phrase is PAP.

The fragment is a predicate on the existing syntax. Its values are variables,
scalar and Boolean literals, the constant π, operation rows, and conditionals.
Its code returns such a value, includes a probability grade in the s-finite
one, or binds a numeric value for a continuation of the same kind.
Every variable of the context has a numeric carrier, so an environment is read
off a real vector whose coordinates lie in the carriers' reals. The last
coordinate is the innermost variable.

A value's meaning is its evaluation, which a return reads as a Dirac kernel.
A code's meaning is its law on the first-order carriers, on any region where it
is safe, at any point of the region holding the environment, and here that law
is a Dirac mass. A bind's source law is then a Dirac mass at a point its
continuation's region holds, so the continuation is read there. Either way the reading is PAP
on exactly the carriers' reals, in the sense of `Output.PAP`. A row is composed
with the representation of its operands. A conditional cuts the domain into its
condition's two c-analytic fibres and glues each branch's representation over
its fibre. A fibre may be empty, and then it is an empty piece of the glue.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Reading.PAP

open Probability.Measure
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real.FiniteVector (carrier is_open_univ pairVector)
open Probability.Analysis.Real.PowerSeries
open Probability.Analysis.PAP
open Safe.FirstOrder (FirstOrderInterpretation)

/-! ### Carriers -/

namespace Scalar

/-- A carrier element stands for a real of its carrier's domain. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Scalar.toReal_domain {ty : Syntax.Type.Ty}
    (scalar : Carrier.PAP.Scalar ty) (value : ty.denote Carrier.Base.base) :
    scalar.domain (scalar.toReal value) := by
  cases scalar with
  | real _ => exact Subtype.property value
  | unit => rfl

private theorem _root_.RePPL.Ch.Carrier.PAP.Scalar.domain_of_eq {ty : Syntax.Type.Ty}
    (scalar : Carrier.PAP.Scalar ty) {real : selection.Carrier}
    {value : ty.denote Carrier.Base.base} (equal : real = scalar.toReal value) :
    scalar.domain real :=
  equal ▸ scalar.toReal_domain value

/-- Reading back the real a carrier element stands for gives the element. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Scalar.ofReal_of_eq {ty : Syntax.Type.Ty}
    (scalar : Carrier.PAP.Scalar ty) {real : selection.Carrier}
    {value : ty.denote Carrier.Base.base} (equal : real = scalar.toReal value)
    (member : scalar.domain real) : scalar.ofReal real member = value := by
  subst equal
  cases scalar <;> rfl

/-- A numeric carrier is first order. -/
theorem _root_.RePPL.Ch.Carrier.PAP.Scalar.firstOrder :
    {ty : Syntax.Type.Ty} → Carrier.PAP.Scalar ty → Syntax.FirstOrder ty
  | _, .real domain => .real domain
  | _, .unit => .unit

end Scalar

/-- A type is read as one output at most. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Output.eq {ty : Syntax.Type.Ty}
    (first second : Carrier.PAP.Output ty) : first = second := by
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
def ScalarContext : Syntax.Core.Ctx → Type
  | [] => PUnit
  | ty :: context => Carrier.PAP.Scalar ty × ScalarContext context

namespace ScalarContext

/-- The coordinates of a vector before its last one. -/
def front {dimension : Nat} (point : carrier (dimension + 1)) : carrier dimension :=
  fun index => point (Fin.castAdd 1 index)

/-- The vectors whose every coordinate lies in its variable's carrier. -/
def domain : {context : Syntax.Core.Ctx} → ScalarContext context → Set (carrier context.length)
  | [], _ => Set.univ
  | _ :: _, scalars =>
      fun point => domain scalars.2 (front point) ∧ scalars.1.domain (point (Fin.last _))

/-- The environment a vector of the domain stands for. -/
def environment :
    {context : Syntax.Core.Ctx} →
      (scalars : ScalarContext context) →
      (point : carrier context.length) →
      scalars.domain point →
      Syntax.Core.Env Carrier.Base.base context
  | [], _, _, _ => ()
  | _ :: _, scalars, point, member =>
      (scalars.1.ofReal (point (Fin.last _)) (And.right member),
        environment scalars.2 (front point) (And.left member))

private theorem domain_analytic_at :
    {context : Syntax.Core.Ctx} →
      (scalars : ScalarContext context) →
      {dimension : Nat} →
      (embed : Fin context.length → Fin dimension) →
      AnalyticSet
        (fun point : carrier dimension => scalars.domain (fun index => point (embed index)))
  | [], _, dimension, _ => analytic_set_univ dimension
  | _ :: _, scalars, _, embed =>
      analytic_set_inter (domain_analytic_at scalars.2 (fun index => embed (Fin.castAdd 1 index)))
        (scalars.1.analytic_domain (embed (Fin.last _)))

/-- The domain is an analytic set: finitely many coordinate constraints. -/
@[trust_claim] theorem domain_analytic {context : Syntax.Core.Ctx}
    (scalars : ScalarContext context) : AnalyticSet scalars.domain :=
  domain_analytic_at scalars id

theorem environment_congr {context : Syntax.Core.Ctx} (scalars : ScalarContext context)
    {first second : carrier context.length} (equal : first = second)
    (firstMember : scalars.domain first) (secondMember : scalars.domain second) :
    scalars.environment first firstMember = scalars.environment second secondMember := by
  subst equal
  rfl

/-- A variable's carrier. -/
def lookup :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      ScalarContext context →
      Syntax.Core.Var context ty →
      Carrier.PAP.Scalar ty
  | _, _, scalars, .head => scalars.1
  | _, _, scalars, .tail boundVar => lookup scalars.2 boundVar

/-- A variable's coordinate. -/
def coordinate :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      Syntax.Core.Var context ty →
      Fin context.length
  | _, _, .head => Fin.last _
  | _, _, .tail boundVar => Fin.castAdd 1 (coordinate boundVar)

/-- A variable reads its coordinate. -/
@[trust_claim] theorem lookup_get :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      (scalars : ScalarContext context) →
      (boundVar : Syntax.Core.Var context ty) →
      (point : carrier context.length) →
      (member : scalars.domain point) →
      (scalars.lookup boundVar).toReal
          (boundVar.get Carrier.Base.base (scalars.environment point member)) =
        point (coordinate boundVar)
  | _, _, scalars, .head, _, member =>
      Carrier.PAP.Scalar.toReal_ofReal scalars.1 _ (And.right member)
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
@[trust_claim] theorem environment_extend {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (scalar : Carrier.PAP.Scalar ty) (scalars : ScalarContext context)
    {point : carrier context.length} (member : scalars.domain point)
    {value : ty.denote Carrier.Base.base} {vector : carrier 1}
    (equal : vector 0 = scalar.toReal value)
    (extended : domain (context := ty :: context) (scalar, scalars) (pairVector point vector)) :
    environment (context := ty :: context) (scalar, scalars) (pairVector point vector) extended =
      (value, scalars.environment point member) :=
  Prod.ext (Carrier.PAP.Scalar.ofReal_of_eq scalar ((pairVector_last point vector).trans equal) _)
    (environment_congr scalars (front_pairVector point vector) _ _)

/-- A point extended by a real of the head carrier lies in the extended domain. -/
theorem extend_domain {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (scalar : Carrier.PAP.Scalar ty) (scalars : ScalarContext context)
    {point : carrier context.length} {vector : carrier 1} (member : scalars.domain point)
    (holds : scalar.domain (vector 0)) :
    domain (context := ty :: context) (scalar, scalars) (pairVector point vector) := by
  refine ⟨?_, ?_⟩
  · show scalars.domain (front (pairVector point vector))
    rw [front_pairVector]
    exact member
  · show scalar.domain (pairVector point vector (Fin.last _))
    rw [pairVector_last]
    exact holds

end ScalarContext

/-! ### Readings -/

/-- A representation of a total map that reads a numeric result proves it PAP. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Output.scalar_pap_of_representation
    {dimension : Nat} {ty : Syntax.Type.Ty} (target : Carrier.PAP.Scalar ty)
    {domain : Set (carrier dimension)} (domainAnalytic : CAnalytic domain)
    {reading : (point : carrier dimension) → domain point → ty.denote Carrier.Base.base}
    {function : carrier dimension → carrier 1} (representation : PAPRepresentation domain function)
    (agrees : ∀ point member, function point = linePoint (target.toReal (reading point member))) :
    (Carrier.PAP.Output.scalar target).PAP domain reading := by
  let map := PartialPAP.ofRepresentation domainAnalytic
    (fun point => linePoint (target.toReal (reading point.val point.property))) representation
    (fun point => (agrees point.val point.property).symm)
  exact ⟨map, rfl, fun point member => PartialPAP.totalize_on_domain map member⟩

/-- A numeric PAP reading is read by a represented total map. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Output.PAP.representation {dimension : Nat}
    {ty : Syntax.Type.Ty} {target : Carrier.PAP.Scalar ty} {domain : Set (carrier dimension)}
    {reading : (point : carrier dimension) → domain point → ty.denote Carrier.Base.base}
    (pap : (Carrier.PAP.Output.scalar target).PAP domain reading) :
    ∃ function : carrier dimension → carrier 1,
      Nonempty (PAPRepresentation domain function) ∧
        ∀ point member, function point = linePoint (target.toReal (reading point member)) := by
  obtain ⟨map, domainEq, values⟩ := pap
  subst domainEq
  exact ⟨map.totalize, ⟨map.representation⟩, values⟩

/-- A representation on a set represents the map on any set of the same
points. -/
theorem representation_of_iff {source target : Nat} {first second : Set (carrier source)}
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
  ⟨PAPRepresentation.single (witness := fun point => point) domainAnalytic (is_open_univ dimension)
      (fun _ _ => True.intro)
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

/-- A constant map is one analytic piece on an analytic set. -/
theorem constant_representation {source target : Nat} {domain : Set (carrier source)}
    (domainAnalytic : AnalyticSet domain) (value : carrier target) :
    Nonempty (PAPRepresentation domain (fun _ => value)) :=
  ⟨PAPRepresentation.single (witness := fun _ => value) domainAnalytic (is_open_univ source)
      (fun _ _ => True.intro)
      (fun coordinate => analytic_on_constant (is_open_univ source) (value coordinate))
      (fun _ _ => rfl)⟩

/-- A reading that factors through a row on a represented map is PAP where the
map lands in the row's domain. A numeric result composes the representations,
and a Boolean one pulls the row's fibres back. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Output.PAP.comp {source middle : Nat}
    {ty : Syntax.Type.Ty} {output : Carrier.PAP.Output ty} {rowDomain : Set (carrier middle)}
    {row : (point : carrier middle) → rowDomain point → ty.denote Carrier.Base.base}
    (rowPAP : output.PAP rowDomain row) {domain : Set (carrier source)}
    (domainAnalytic : CAnalytic domain) {inner : carrier source → carrier middle}
    (innerRepresentation : PAPRepresentation domain inner)
    (lands : ∀ point, domain point → rowDomain (inner point))
    {reading : (point : carrier source) → domain point → ty.denote Carrier.Base.base}
    (agrees : ∀ point member, reading point member = row (inner point) (lands point member)) :
    output.PAP domain reading := by
  cases output with
  | scalar target =>
      obtain ⟨function, ⟨rowRepresentation⟩, rowAgrees⟩ := rowPAP.representation
      obtain ⟨composed⟩ := representation_of_iff
        (fun point => ⟨And.left, fun member => ⟨member, lands point member⟩⟩)
        (innerRepresentation.comp rowRepresentation)
      refine Carrier.PAP.Output.scalar_pap_of_representation target domainAnalytic composed ?_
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
@[trust_claim] theorem constant_pap {dimension : Nat} {ty : Syntax.Type.Ty}
    (target : Carrier.PAP.Scalar ty) {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain) (value : ty.denote Carrier.Base.base) :
    (Carrier.PAP.Output.scalar target).PAP domain (fun _ _ => value) :=
  Carrier.PAP.analytic_row_pap target domainAnalytic
    (analytic_on_constant (is_open_univ dimension) (target.toReal value)) (fun _ _ => rfl)

/-- A constant Boolean reading has the domain and the empty set as fibres. -/
@[trust_claim] theorem constant_bool_pap {dimension : Nat} {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain) (value : Bool) :
    Carrier.PAP.Output.bool.PAP domain (fun _ _ => value) := by
  have whole : CAnalytic domain := c_analytic_of_analytic domainAnalytic
  have empty : CAnalytic (Set.empty : Set (carrier dimension)) :=
    c_analytic_of_analytic (analytic_set_empty dimension)
  have always (value : Bool) : CAnalytic (fun point => ∃ _ : domain point, value = value) :=
    c_analytic_congr (fun _ => ⟨fun member => ⟨member, rfl⟩, fun ⟨member, _⟩ => member⟩) whole
  have never {first second : Bool} (different : first ≠ second) : CAnalytic
      (fun point => ∃ _ : domain point, first = second) :=
    c_analytic_congr (fun _ => ⟨False.elim, fun ⟨_, same⟩ => different same⟩) empty
  cases value with
  | false => exact ⟨never Bool.false_ne_true, always false⟩
  | true => exact ⟨always true, never (fun same => Bool.false_ne_true same.symm)⟩

/-- The glued map of a conditional: the first branch's map where the condition
holds, and the second's elsewhere. -/
private noncomputable def conditional {source target : Nat} (domain : Set (carrier source))
    (condition : (point : carrier source) → domain point → Bool)
    (first second : carrier source → carrier target) (point : carrier source) : carrier target := by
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
    (condition : (point : carrier source) → domain point → Bool) : Nat → Set (carrier source)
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
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Output.PAP.cond {dimension : Nat}
    {ty : Syntax.Type.Ty} {output : Carrier.PAP.Output ty} {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain)
    {condition : (point : carrier dimension) → domain point → Bool}
    {first second reading : (point : carrier dimension) →
      domain point →
      ty.denote Carrier.Base.base}
    (conditionPAP : Carrier.PAP.Output.bool.PAP domain condition)
    (firstPAP : output.PAP domain first) (secondPAP : output.PAP domain second)
    (whenTrue : ∀ point member,
      condition point member = true → reading point member = first point member)
    (whenFalse : ∀ point member,
      condition point member = false → reading point member = second point member) :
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
      have glued :=
        PAPRepresentation.glue representations (conditionalPieces_pairwise domain condition)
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
      refine Carrier.PAP.Output.scalar_pap_of_representation target
        (c_analytic_of_analytic domainAnalytic) onDomain ?_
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
      have fibre (value : Bool) (firstFibre : CAnalytic
        (fun point => ∃ member, first point member = value)) (secondFibre : CAnalytic
          (fun point => ∃ member, second point member = value)) : CAnalytic
              (fun point => ∃ member, reading point member = value) := by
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
                exact ⟨0, ⟨member, holds⟩, member, (whenTrue point member holds).symm.trans reads⟩
            | false =>
                exact ⟨1, ⟨member, holds⟩, member, (whenFalse point member holds).symm.trans reads⟩
        · rcases index with _ | _ | index
          · exact c_analytic_inter trueAnalytic firstFibre
          · exact c_analytic_inter falseAnalytic secondFibre
          · exact c_analytic_inter trueAnalytic firstFibre
      exact ⟨fibre true firstTrue secondTrue, fibre false firstFalse secondFalse⟩

/-- The pieces of a domain split by a test: the points inside it, the points
outside it, and nothing else. Either side may be empty. -/
private def splitPieces {dimension : Nat} (domain : Set (carrier dimension))
    (inside : carrier dimension → Prop) : Nat → Set (carrier dimension)
  | 0 => fun point => domain point ∧ inside point
  | 1 => fun point => domain point ∧ ¬inside point
  | _ + 2 => Set.empty

private theorem splitPieces_pairwise {dimension : Nat} (domain : Set (carrier dimension))
    (inside : carrier dimension → Prop) : Set.PairwiseDisjoint (splitPieces domain inside) := by
  intro first second different point inFirst inSecond
  rcases first with _ | _ | first <;> rcases second with _ | _ | second
  · exact different rfl
  · obtain ⟨_, holds⟩ := inFirst
    obtain ⟨_, fails⟩ := inSecond
    exact fails holds
  · exact inSecond
  · obtain ⟨_, fails⟩ := inFirst
    obtain ⟨_, holds⟩ := inSecond
    exact fails holds
  · exact different rfl
  · exact inSecond
  all_goals exact inFirst

private theorem splitPieces_cover {dimension : Nat} (domain : Set (carrier dimension))
    (inside : carrier dimension → Prop) (point : carrier dimension) :
    Set.iUnion (splitPieces domain inside) point ↔ domain point := by
  classical
  constructor
  · rintro ⟨index, inPiece⟩
    rcases index with _ | _ | index
    · exact inPiece.1
    · exact inPiece.1
    · exact False.elim inPiece
  · intro member
    by_cases holds : inside point
    · exact ⟨0, member, holds⟩
    · exact ⟨1, member, holds⟩

/-- A reading split by a test is PAP where each side is PAP on its own part of
the domain. A numeric result glues the two sides' representations. A Boolean
result's fibres are the unions of the sides' fibres. The sides' parts need no
separate premise: a PAP reading's domain is already c-analytic. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.PAP.Output.PAP.split {dimension : Nat}
    {ty : Syntax.Type.Ty} {output : Carrier.PAP.Output ty} {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain) {inside : carrier dimension → Prop}
    {first : (point : carrier dimension) →
      domain point ∧ inside point →
      ty.denote Carrier.Base.base}
    {second : (point : carrier dimension) →
      domain point ∧ ¬inside point →
      ty.denote Carrier.Base.base}
    {reading : (point : carrier dimension) → domain point → ty.denote Carrier.Base.base}
    (firstPAP : output.PAP (fun point => domain point ∧ inside point) first)
    (secondPAP : output.PAP (fun point => domain point ∧ ¬inside point) second)
    (whenInside : ∀ point member (holds : inside point),
      reading point member = first point ⟨member, holds⟩)
    (whenOutside : ∀ point member (fails : ¬inside point),
      reading point member = second point ⟨member, fails⟩) : output.PAP domain reading := by
  classical
  cases output with
  | scalar target =>
      obtain ⟨firstFunction, ⟨firstRepresentation⟩, firstAgrees⟩ := firstPAP.representation
      obtain ⟨secondFunction, ⟨secondRepresentation⟩, secondAgrees⟩ :=
        secondPAP.representation
      let pieces := splitPieces domain inside
      let functions : Nat → carrier dimension → carrier 1
        | 0 => firstFunction
        | 1 => secondFunction
        | _ + 2 => firstFunction
      obtain ⟨onNothing⟩ := empty_representation (source := dimension) firstFunction
      let representations : ∀ index, PAPRepresentation (pieces index) (functions index)
        | 0 => firstRepresentation
        | 1 => secondRepresentation
        | _ + 2 => onNothing
      have glued := PAPRepresentation.glue representations (splitPieces_pairwise domain inside)
        (fun point => if inside point then firstFunction point else secondFunction point) (by
          intro index point inPiece
          rcases index with _ | _ | index
          · obtain ⟨_, holds⟩ := inPiece
            exact ite_eq_left holds
          · obtain ⟨_, fails⟩ := inPiece
            exact ite_eq_right fails
          · exact False.elim inPiece)
      obtain ⟨onDomain⟩ := representation_of_iff (splitPieces_cover domain inside) glued
      refine Carrier.PAP.Output.scalar_pap_of_representation target (c_analytic_of_analytic domainAnalytic)
        onDomain ?_
      intro point member
      show (if inside point then firstFunction point else secondFunction point) = _
      by_cases holds : inside point
      · rw [ite_eq_left holds, whenInside point member holds]
        exact firstAgrees point ⟨member, holds⟩
      · rw [ite_eq_right holds, whenOutside point member holds]
        exact secondAgrees point ⟨member, holds⟩
  | bool =>
      obtain ⟨firstTrue, firstFalse⟩ := firstPAP
      obtain ⟨secondTrue, secondFalse⟩ := secondPAP
      have fibre (value : Bool)
          (firstFibre : CAnalytic (fun point => ∃ member, first point member = value))
          (secondFibre : CAnalytic (fun point => ∃ member, second point member = value)) :
          CAnalytic (fun point => ∃ member, reading point member = value) := by
        let halves : Nat → Set (carrier dimension) := twoValues
          (fun point => ∃ member, first point member = value)
          (fun point => ∃ member, second point member = value)
        refine c_analytic_congr (first := Set.iUnion halves) (fun point => ?_)
          (c_analytic_iUnion (fun index => ?_))
        · constructor
          · rintro ⟨index, inHalf⟩
            rcases index with _ | _ | index
            · obtain ⟨⟨member, holds⟩, reads⟩ := inHalf
              exact ⟨member, (whenInside point member holds).trans reads⟩
            · obtain ⟨⟨member, fails⟩, reads⟩ := inHalf
              exact ⟨member, (whenOutside point member fails).trans reads⟩
            · obtain ⟨⟨member, holds⟩, reads⟩ := inHalf
              exact ⟨member, (whenInside point member holds).trans reads⟩
          · rintro ⟨member, reads⟩
            by_cases holds : inside point
            · exact ⟨0, ⟨member, holds⟩, (whenInside point member holds).symm.trans reads⟩
            · exact ⟨1, ⟨member, holds⟩, (whenOutside point member holds).symm.trans reads⟩
        · rcases index with _ | _ | index
          · exact firstFibre
          · exact secondFibre
          · exact firstFibre
      exact ⟨fibre true firstTrue secondTrue, fibre false firstFalse secondFalse⟩

/-- What purity the fragment carries at each judgment: a value of the fragment
is pure at first-order carriers, because every variable it reads has a total
type. -/
def NumericPure {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Prop
  | .val _, phrase => Carrier.Space.FirstOrderContext context → Syntax.Core.Pure phrase
  | _, _ => True

/-- A classified case is pure where its classifier's operand and its arms are.
The arms read the unit and the payload carrier, both first order. -/
private theorem split_pure {context : Syntax.Core.Ctx} {payload ty : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp (.real .all) (.sum .unit payload))
    (operand : Syntax.Core.Phrase context (.val (.real .all)))
    (left : Syntax.Core.Phrase ((ty% Unit) :: context) (.val ty))
    (right : Syntax.Core.Phrase (payload :: context) (.val ty)) (operandPure : NumericPure operand)
    (leftPure : NumericPure left) (rightPure : NumericPure right) :
    NumericPure
      (Syntax.Core.Phrase.valueSumCases (Syntax.Core.Phrase.unary op operand) left right) :=
  fun environment =>
    Bool.and_eq_true_iff.mpr ⟨operandPure environment,
      Bool.and_eq_true_iff.mpr
        ⟨leftPure
            (Carrier.Space.FirstOrderContext.cons Carrier.PAP.Scalar.unit.firstOrder environment),
          rightPure (Carrier.Space.FirstOrderContext.cons op.payloadScalar.firstOrder environment)⟩⟩

private abbrev PureFragment {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  phrase.NumericFragment → NumericPure phrase

private theorem pure_fragment {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) :
    PureFragment phrase ∧ phrase.AtOperand PureFragment := by
  refine Syntax.Core.Phrase.walk
    (motive := fun _ _ phrase => PureFragment phrase ∧ phrase.AtOperand PureFragment) ?_ phrase
  exact { var := fun boundVar => by
            exact ⟨fun _ environment => (environment.lookup boundVar).total, trivial⟩
          unit := by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          atomEq := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          indexEq := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          indexArith := fun _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          literal := fun _ _ => by exact ⟨fun _ _ => rfl, trivial⟩
          pair := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          projectFirst := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          projectSecond := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          inl := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          inr := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          valueSumCases := fun scrutinee left right scrutineePure leftPure rightPure => by
            refine ⟨?_, trivial⟩
            intro fragment
            have head := Carrier.PAP.Fragment.valueSumCases_head fragment
            cases scrutinee with
            | unary op operand =>
                obtain ⟨_, operandIn, leftIn, rightIn⟩ := fragment
                cases op <;>
                  exact split_pure _ operand left right (scrutineePure.2 operandIn)
                    (leftPure.1 leftIn) (rightPure.1 rightIn)
            | _ => cases head
          lam := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          app := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          ite := fun condition left right conditionPure leftPure rightPure => by
            exact ⟨fun fragment environment =>
                Bool.and_eq_true_iff.mpr ⟨conditionPure.1 fragment.1 environment,
                  Bool.and_eq_true_iff.mpr
                    ⟨leftPure.1 fragment.2.1 environment, rightPure.1 fragment.2.2 environment⟩⟩,
              trivial⟩
          nullary := fun _ => by exact ⟨fun _ _ => rfl, trivial⟩
          unary := fun op operand operandPure => by
            exact ⟨fun fragment environment => operandPure.1 fragment.operand environment,
              operandPure.1⟩
          binary := fun op left right leftPure rightPure => by
            exact ⟨fun fragment environment =>
                Bool.and_eq_true_iff.mpr ⟨leftPure.1 fragment.binary_parts.1 environment,
                  rightPure.1 fragment.binary_parts.2 environment⟩,
              trivial⟩
          reduce := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          tabulate := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          tensorIndex := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          dotGeneral := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          scatterAdd := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          roll := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          unroll := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          fold := fun _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          argsNil := by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          argsCons := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          ret := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          prim := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          lift := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          bind := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          score := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          sumCases := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          superpose := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          mem := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          memRec := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          vmap := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          thunk := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          force := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          promote := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          fail := by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          fix := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          rankFix := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          foldM := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment
          normalizeTotal := fun _ _ => by
            refine ⟨?_, trivial⟩
            first
              | exact fun _ => trivial
              | exact fun fragment => False.elim fragment }

theorem numeric_pure {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : phrase.NumericFragment → NumericPure phrase :=
  (pure_fragment phrase).1

/-- What the fragment's theorem states at each judgment. A value's evaluation
is PAP on the context's reals. A code's law, on any region where it is safe and
at any point holding the environment, is a Dirac mass at a reading that is PAP
there. -/
def FragmentPAP {context : Syntax.Core.Ctx} :
    {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Prop
  | .val ty, phrase =>
      ∀ (scalars : ScalarContext context) (pure : Syntax.Core.Pure phrase)
        (output : Carrier.PAP.Output ty),
        output.PAP scalars.domain (fun point member =>
          phrase.eval Carrier.Base.base pure (scalars.environment point member))
  | .code grade ty, phrase =>
      ∀ (scalars : ScalarContext context) (environment : Carrier.Space.FirstOrderContext context)
        (result : Syntax.FirstOrder ty) (output : Carrier.PAP.Output ty),
        ∃ reading : (point : carrier context.length) → scalars.domain point → ty.denote Carrier.Base.base,
          output.PAP scalars.domain reading ∧
            ∀ point member (region : Safe.Region context) (safe : Safe phrase region)
              (inside : region.space.Carrier),
              inside.val =
                  FirstOrder.Values.ofAtomicEnvironmentHom environment
                    (scalars.environment point member) →
                FirstOrder.Values.lawMeasure grade result
                    (Safe.meaningOn phrase region safe inside) =
                  Measure.dirac result.space (reading point member)
  | .args _, _ => True

/-! ### Classified cases -/

/-- The parts of a domain where a classified operand's reals lie in the payload
carrier, and where they do not. Each is c-analytic. -/
@[trust_claim] theorem classified_fibres {context : Syntax.Core.Ctx} {payload : Syntax.Type.Ty}
    {scalars : ScalarContext context} (op : Syntax.Core.UnaryOp (.real .all) (.sum .unit payload))
    {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function) :
    CAnalytic (fun point => scalars.domain point ∧ op.payloadScalar.domain (function point 0)) ∧
      CAnalytic (fun point => scalars.domain point ∧ ¬op.payloadScalar.domain (function point 0)) :=
  ⟨pap_preimage_c_analytic representation op.classify_fibres.1,
    pap_preimage_c_analytic representation op.classify_fibres.2⟩

/-- An arm of a classified case, read at the point extended by a represented
real of its carrier, is PAP on the part of the domain where it is read. -/
private theorem arm_pap {context : Syntax.Core.Ctx} {payload ty : Syntax.Type.Ty}
    (scalar : Carrier.PAP.Scalar payload) (scalars : ScalarContext context)
    {output : Carrier.PAP.Output ty} {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    {part : Set (carrier context.length)}
    (partAnalytic : CAnalytic (fun point => scalars.domain point ∧ part point))
    (holds : ∀ point, scalars.domain point → part point → scalar.domain (function point 0))
    {arm : (point : carrier (payload :: context).length) →
      ScalarContext.domain (context := payload :: context) (scalar, scalars) point →
      ty.denote Carrier.Base.base}
    (armPAP : output.PAP (ScalarContext.domain (context := payload :: context) (scalar, scalars))
      arm) :
    output.PAP (fun point => scalars.domain point ∧ part point) (fun point member =>
      arm (pairVector point (function point))
        (ScalarContext.extend_domain scalar scalars member.1 (holds point member.1 member.2))) := by
  obtain ⟨identity⟩ := identity_representation scalars.domain_analytic
  obtain ⟨extended⟩ := representation_of_iff
    (fun point => ⟨And.left, fun member => ⟨member, member⟩⟩)
    (identity.pair representation)
  obtain ⟨restricted⟩ := representation_of_iff
    (fun point => ⟨And.right, fun member => ⟨member.1, member⟩⟩)
    (extended.restrict partAnalytic)
  exact Carrier.PAP.Output.PAP.comp armPAP partAnalytic restricted
    (fun point member =>
      ScalarContext.extend_domain scalar scalars member.1 (holds point member.1 member.2))
    (fun _ _ => rfl)

/-- A classified case of fragment values is PAP. Where the operand's real lies
in the payload carrier, the case reads the right arm at that real; elsewhere it
reads the left arm at the unit. -/
private theorem value_split_pap {context : Syntax.Core.Ctx} {payload ty : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp (.real .all) (.sum .unit payload))
    (operand : Syntax.Core.Phrase context (.val (.real .all)))
    (left : Syntax.Core.Phrase ((ty% Unit) :: context) (.val ty))
    (right : Syntax.Core.Phrase (payload :: context) (.val ty)) (operandPAP : FragmentPAP operand)
    (leftPAP : FragmentPAP left) (rightPAP : FragmentPAP right) :
    FragmentPAP
      (Syntax.Core.Phrase.valueSumCases (Syntax.Core.Phrase.unary op operand) left right) := by
  intro scalars pure output
  have operandPure : Syntax.Core.Pure operand := Syntax.Core.Pure.left pure
  obtain ⟨function, ⟨representation⟩, agrees⟩ :=
    (operandPAP scalars operandPure (.scalar (.real .all))).representation
  obtain ⟨insideAnalytic, outsideAnalytic⟩ := classified_fibres op representation
  obtain ⟨zeroRepresentation⟩ :=
    constant_representation scalars.domain_analytic (fun _ => zero : carrier 1)
  refine Carrier.PAP.Output.PAP.split scalars.domain_analytic
    (arm_pap op.payloadScalar scalars representation insideAnalytic (fun _ _ holds => holds)
      (rightPAP (op.payloadScalar, scalars) (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure))
        output))
    (arm_pap Carrier.PAP.Scalar.unit scalars zeroRepresentation outsideAnalytic (fun _ _ _ => rfl)
      (leftPAP (Carrier.PAP.Scalar.unit, scalars)
        (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure)) output))
    ?_ ?_
  · intro point member holds
    have operandEqual : function point 0 =
        (operand.eval Carrier.Base.base operandPure (scalars.environment point member)).val :=
      congrFun (agrees point member) 0
    have inside : op.payloadScalar.domain
        (operand.eval Carrier.Base.base operandPure (scalars.environment point member)).val :=
      operandEqual ▸ holds
    simp only [phrase_eval]
    rw [op.classify_inr inside]
    exact congrArg (right.eval Carrier.Base.base _)
      (ScalarContext.environment_extend op.payloadScalar scalars member
        (operandEqual.trans (Carrier.PAP.Scalar.toReal_ofReal _ _ inside).symm) _).symm
  · intro point member fails
    have operandEqual : function point 0 =
        (operand.eval Carrier.Base.base operandPure (scalars.environment point member)).val :=
      congrFun (agrees point member) 0
    have outside : ¬op.payloadScalar.domain
        (operand.eval Carrier.Base.base operandPure (scalars.environment point member)).val := fun inside =>
          fails (operandEqual ▸ inside)
    simp only [phrase_eval]
    rw [op.classify_inl outside]
    exact congrArg (left.eval Carrier.Base.base _)
      (ScalarContext.environment_extend Carrier.PAP.Scalar.unit scalars member (value := ()) rfl
        _).symm

/-- A classified case of fragment code is a Dirac mass at the glued reading of
its arms. Where the operand's real lies in the payload carrier, the scrutinee
is tagged right and the law is the right arm's at that real; elsewhere it is
tagged left and the law is the left arm's at the unit. -/
private theorem code_split_pap {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {payload ty : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp (.real .all) (.sum .unit payload))
    (operand : Syntax.Core.Phrase context (.val (.real .all)))
    (left : Syntax.Core.Code ((ty% Unit) :: context) grade ty)
    (right : Syntax.Core.Code (payload :: context) grade ty)
    (operandFragment : operand.NumericFragment) (operandPAP : FragmentPAP operand)
    (leftPAP : FragmentPAP left) (rightPAP : FragmentPAP right) :
    FragmentPAP (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.unary op operand) left right) := by
  classical
  intro scalars environment result output
  have operandPure : Syntax.Core.Pure operand := numeric_pure operand operandFragment environment
  obtain ⟨function, ⟨representation⟩, agrees⟩ :=
    (operandPAP scalars operandPure (.scalar (.real .all))).representation
  obtain ⟨insideAnalytic, outsideAnalytic⟩ := classified_fibres op representation
  obtain ⟨zeroRepresentation⟩ :=
    constant_representation scalars.domain_analytic (fun _ => zero : carrier 1)
  obtain ⟨rightReading, rightReadingPAP, rightLaw⟩ := rightPAP (op.payloadScalar, scalars)
    (Carrier.Space.FirstOrderContext.cons op.payloadScalar.firstOrder environment) result output
  obtain ⟨leftReading, leftReadingPAP, leftLaw⟩ := leftPAP (Carrier.PAP.Scalar.unit, scalars)
    (Carrier.Space.FirstOrderContext.cons Carrier.PAP.Scalar.unit.firstOrder environment) result output
  refine ⟨fun point member =>
      if holds : op.payloadScalar.domain (function point 0) then
        rightReading (pairVector point (function point))
          (ScalarContext.extend_domain _ scalars member holds)
      else leftReading (pairVector point (fun _ => zero))
        (ScalarContext.extend_domain Carrier.PAP.Scalar.unit scalars member rfl),
    Carrier.PAP.Output.PAP.split scalars.domain_analytic
      (arm_pap op.payloadScalar scalars representation insideAnalytic
        (fun _ _ holds => holds) rightReadingPAP)
      (arm_pap Carrier.PAP.Scalar.unit scalars zeroRepresentation outsideAnalytic
        (fun _ _ _ => rfl) leftReadingPAP)
      (fun _ _ holds => dite_eq_left holds) (fun _ _ fails => dite_eq_right fails),
    fun point member region safe regionPoint located => ?_⟩
  have scrutineeSafe := Safe.sumCases_scrutinee safe
  have leftSafe := Safe.sumCases_first safe
  have rightSafe := Safe.sumCases_second safe
  have read := Adequacy.scrutinee_read Carrier.PAP.Scalar.unit.firstOrder op.payloadScalar.firstOrder operandPure
    scrutineeSafe regionPoint located
  have unaryEval : (Syntax.Core.Phrase.unary op operand).eval Carrier.Base.base operandPure (scalars.environment point member) =
      op.eval Carrier.Base.base (operand.eval Carrier.Base.base operandPure (scalars.environment point member)) := by
    simp only [phrase_eval]
  have operandEqual : function point 0 =
      (operand.eval Carrier.Base.base operandPure (scalars.environment point member)).val :=
    congrFun (agrees point member) 0
  generalize tagged :
    Safe.meaningOn (Syntax.Core.Phrase.unary op operand) _ scrutineeSafe regionPoint = tag at read
  by_cases holds : op.payloadScalar.domain (function point 0)
  · have inside : op.payloadScalar.domain
        (operand.eval Carrier.Base.base operandPure (scalars.environment point member)).val :=
      operandEqual ▸ holds
    have classified := (read.trans unaryEval).trans (op.classify_inr inside)
    cases tag with
    | inl value => exact (Bool.false_ne_true (congrArg Sum.isLeft classified).symm).elim
    | inr value =>
        have payloadValue : Space.Comparison.toAtomic op.payloadScalar.firstOrder value =
            op.payloadScalar.ofReal _ inside := Sum.inr.inj classified
        rw [LawOn.lawMeasure_sumCasesOn_right _ left right safe scrutineeSafe rightSafe
          result regionPoint tagged]
        simp only [dite_eq_left holds]
        refine rightLaw _ _ _ rightSafe _ ?_
        rw [ScalarContext.environment_extend op.payloadScalar scalars member
          (operandEqual.trans (Carrier.PAP.Scalar.toReal_ofReal _ _ inside).symm)]
        show (value, regionPoint.val) =
          (Space.Comparison.ofAtomic op.payloadScalar.firstOrder (op.payloadScalar.ofReal _ inside),
            FirstOrder.Values.ofAtomicEnvironmentHom environment (scalars.environment point member))
        exact Prod.ext ((Space.Comparison.ofAtomic_toAtomic op.payloadScalar.firstOrder value).symm.trans
          (congrArg (fun real => Space.Comparison.ofAtomic op.payloadScalar.firstOrder real)
            payloadValue)) located
  · have outside : ¬op.payloadScalar.domain
        (operand.eval Carrier.Base.base operandPure (scalars.environment point member)).val :=
      fun inside => holds (operandEqual ▸ inside)
    have classified := (read.trans unaryEval).trans (op.classify_inl outside)
    cases tag with
    | inr value => exact (Bool.false_ne_true (congrArg Sum.isLeft classified)).elim
    | inl value =>
        rw [LawOn.lawMeasure_sumCasesOn_left _ left right safe scrutineeSafe leftSafe
          result regionPoint tagged]
        simp only [dite_eq_right holds]
        refine leftLaw _ _ _ leftSafe _ ?_
        rw [ScalarContext.environment_extend Carrier.PAP.Scalar.unit scalars member (value := ()) rfl]
        show (value, regionPoint.val) =
          (Space.Comparison.ofAtomic Carrier.PAP.Scalar.unit.firstOrder (),
            FirstOrder.Values.ofAtomicEnvironmentHom environment (scalars.environment point member))
        exact Prod.ext (Space.Comparison.ofAtomic_toAtomic _ value).symm located

private abbrev PAPFragment {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  phrase.NumericFragment → FragmentPAP phrase

private theorem pap_fragment {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) :
    PAPFragment phrase ∧ phrase.AtOperand PAPFragment := by
  refine Syntax.Core.Phrase.walk
    (motive := fun _ _ phrase => PAPFragment phrase ∧ phrase.AtOperand PAPFragment) ?_ phrase
  exact { var := fun boundVar => by
            refine ⟨?_, trivial⟩
            intro _ scalars pure output
            rw [Carrier.PAP.Output.eq output (.scalar (scalars.lookup boundVar))]
            exact Carrier.PAP.analytic_row_pap _ scalars.domain_analytic
              (analytic_on_coordinate (is_open_univ _) (ScalarContext.coordinate boundVar))
              (fun point member => by
                simp only [phrase_eval]
                exact scalars.lookup_get boundVar point member)
          unit := by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          atomEq := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          indexEq := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          indexArith := fun _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          literal := fun form value => by
            refine ⟨?_, trivial⟩
            intro fragment scalars pure output
            cases form with
            | bool =>
                rw [Carrier.PAP.Output.eq output .bool]
                simp only [phrase_eval]
                exact constant_bool_pap scalars.domain_analytic value
            | real domain =>
                rw [Carrier.PAP.Output.eq output (.scalar (.real domain))]
                simp only [phrase_eval]
                exact constant_pap (.real domain) scalars.domain_analytic _
            | _ => exact False.elim fragment
          pair := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          projectFirst := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          projectSecond := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          inl := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          inr := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          valueSumCases := fun scrutinee left right scrutineePAP leftPAP rightPAP => by
            refine ⟨?_, trivial⟩
            intro fragment
            have head := Carrier.PAP.Fragment.valueSumCases_head fragment
            cases scrutinee with
            | unary op operand =>
                obtain ⟨_, operandFragment, leftFragment, rightFragment⟩ := fragment
                cases op <;>
                  exact value_split_pap _ operand left right (scrutineePAP.2 operandFragment)
                    (leftPAP.1 leftFragment) (rightPAP.1 rightFragment)
            | _ => cases head
          lam := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          app := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          ite := fun condition left right conditionPAP leftPAP rightPAP => by
            refine ⟨?_, trivial⟩
            intro fragment scalars pure output
            refine Carrier.PAP.Output.PAP.cond scalars.domain_analytic
              (conditionPAP.1 fragment.1 scalars (Syntax.Core.Pure.left pure) .bool)
              (leftPAP.1 fragment.2.1 scalars (Syntax.Core.Pure.left (Syntax.Core.Pure.right pure))
                output)
              (rightPAP.1 fragment.2.2 scalars
                (Syntax.Core.Pure.right (Syntax.Core.Pure.right pure)) output)
              ?_ ?_
            · intro point member holds
              simp only [phrase_eval]
              rw [holds]
            · intro point member fails
              simp only [phrase_eval]
              rw [fails]
          nullary := fun op => by
            refine ⟨?_, trivial⟩
            intro _ scalars pure output
            cases op with
            | pi =>
                rw [Carrier.PAP.Output.eq output (.scalar (.real .positive))]
                simp only [phrase_eval]
                exact constant_pap (.real .positive) scalars.domain_analytic _
            | positions shape =>
                cases output with
                | scalar target => cases target
          unary := fun op operand operandPAP => by
            refine ⟨?_, operandPAP.1⟩
            intro fragment scalars pure output
            obtain ⟨function, ⟨representation⟩, agrees⟩ :=
              (operandPAP.1 fragment.operand scalars pure (.scalar (op.operandScalar fragment.unary_numeric))).representation
            rw [Carrier.PAP.Output.eq output (op.output fragment.unary_numeric)]
            simp only [phrase_eval]
            exact Carrier.PAP.Output.PAP.comp (op.pap fragment.unary_numeric)
              (c_analytic_of_analytic scalars.domain_analytic) representation
              (fun point member =>
                Carrier.PAP.Scalar.domain_of_eq _ (congrFun (agrees point member) 0))
              (fun point member =>
                congrArg (op.eval Carrier.Base.base)
                  (Carrier.PAP.Scalar.ofReal_of_eq _ (congrFun (agrees point member) 0) _).symm)
          binary := fun op left right leftPAP rightPAP => by
            refine ⟨?_, trivial⟩
            intro fragment scalars pure output
            have numeric := fragment.binary_numeric
            obtain ⟨leftFunction, ⟨leftRepresentation⟩, leftAgrees⟩ :=
              (leftPAP.1 fragment.binary_parts.1 scalars (Syntax.Core.Pure.left pure)
                (.scalar (op.leftScalar numeric))).representation
            obtain ⟨rightFunction, ⟨rightRepresentation⟩, rightAgrees⟩ :=
              (rightPAP.1 fragment.binary_parts.2 scalars (Syntax.Core.Pure.right pure)
                (.scalar (op.rightScalar numeric))).representation
            obtain ⟨paired⟩ := representation_of_iff
              (fun point => ⟨And.left, fun member => ⟨member, member⟩⟩)
              (leftRepresentation.pair rightRepresentation)
            rw [Carrier.PAP.Output.eq output (op.output numeric)]
            simp only [phrase_eval]
            exact Carrier.PAP.Output.PAP.comp (middle := 2) (op.pap numeric)
              (c_analytic_of_analytic scalars.domain_analytic) paired
              (fun point member =>
                ⟨Carrier.PAP.Scalar.domain_of_eq _ (congrFun (leftAgrees point member) 0),
                  Carrier.PAP.Scalar.domain_of_eq _ (congrFun (rightAgrees point member) 0)⟩)
              (fun point member =>
                (congr
                  (congrArg (op.eval Carrier.Base.base)
                    (Carrier.PAP.Scalar.ofReal_of_eq _ (congrFun (leftAgrees point member) 0) _))
                  (Carrier.PAP.Scalar.ofReal_of_eq _ (congrFun (rightAgrees point member) 0)
                    _)).symm)
          reduce := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          tabulate := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          tensorIndex := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          dotGeneral := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          scatterAdd := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          roll := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          unroll := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          fold := fun _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          argsNil := by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          argsCons := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          ret := fun value valuePAP => by
            refine ⟨?_, trivial⟩
            intro fragment scalars environment result output
            have pure := numeric_pure value fragment environment
            refine ⟨fun point member =>
                value.eval Carrier.Base.base pure (scalars.environment point member),
              valuePAP.1 fragment scalars pure output,
              fun point member region safe inside located => ?_⟩
            have reading : FirstOrderInterpretation environment result
                (Syntax.Core.Code.ret value) := ⟨Safe.ret (Safe.of_pure pure _)⟩
            exact (LawOn.kernel_eq_meaningOn reading safe inside located).trans
              (FirstOrderInterpretation.kernel_ret_eval pure reading _)
          prim := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          lift := fun source sourcePAP => by
            refine ⟨?_, trivial⟩
            intro fragment scalars environment result output
            obtain ⟨reading, pap, law⟩ := sourcePAP.1 fragment scalars environment result output
            exact ⟨reading, pap,
              fun point member region safe inside located =>
                (LawOn.lawMeasure_liftOn source safe result inside).trans
                  (law point member region (Safe.lift_body safe) inside located)⟩
          bind := fun source continuation sourcePAP continuationPAP => by
            refine ⟨?_, trivial⟩
            intro fragment scalars environment result output
            obtain ⟨⟨scalar⟩, sourceFragment, continuationFragment⟩ := fragment
            have firstType := scalar.firstOrder
            obtain ⟨sourceReading, sourceReadingPAP, sourceLaw⟩ :=
              sourcePAP.1 sourceFragment scalars environment firstType (.scalar scalar)
            obtain ⟨sourceFunction, ⟨sourceRepresentation⟩, sourceAgrees⟩ :=
              sourceReadingPAP.representation
            obtain ⟨continuationReading, continuationReadingPAP, continuationLaw⟩ :=
              continuationPAP.1 continuationFragment (scalar, scalars)
                (Carrier.Space.FirstOrderContext.cons firstType environment) result output
            obtain ⟨identity⟩ := identity_representation scalars.domain_analytic
            obtain ⟨extended⟩ := representation_of_iff
              (fun point => ⟨And.left, fun member => ⟨member, member⟩⟩)
              (identity.pair sourceRepresentation)
            have lands (point : carrier _) (member : scalars.domain point) : ScalarContext.domain
                (context := _ :: _) (scalar, scalars)
                (pairVector point (sourceFunction point)) := by
              refine ⟨?_, ?_⟩
              · show scalars.domain (ScalarContext.front (pairVector point (sourceFunction point)))
                rw [ScalarContext.front_pairVector]
                exact member
              · show scalar.domain (pairVector point (sourceFunction point) (Fin.last _))
                rw [ScalarContext.pairVector_last]
                exact Carrier.PAP.Scalar.domain_of_eq _ (congrFun (sourceAgrees point member) 0)
            refine ⟨fun point member =>
                continuationReading (pairVector point (sourceFunction point)) (lands point member),
              Carrier.PAP.Output.PAP.comp continuationReadingPAP
                (c_analytic_of_analytic scalars.domain_analytic) extended lands (fun _ _ => rfl),
              fun point member region safe inside located => ?_⟩
            obtain ⟨sourceSafe, continuationRegion, measurable, bodySafe, mass⟩ :=
              Safe.bind_safe_witness safe
            have sourceDirac := sourceLaw point member region sourceSafe inside located
            have entered := LawOn.bind_enters source sourceSafe measurable mass firstType inside
            rw [sourceDirac] at entered
            have enters : continuationRegion
                (Space.Comparison.ofAtomic firstType (sourceReading point member), inside.val) :=
              Probability.Measure.Measure.AE.dirac_point (space := firstType.space)
                (point := sourceReading point member)
                (predicate := fun value =>
                  continuationRegion (Space.Comparison.ofAtomic firstType value, inside.val))
                (FirstOrder.Values.ofAtomic_measurable firstType
                  (Probability.QuasiBorel.SFinite.regionSection_measurable measurable inside))
                entered
            have extended := ScalarContext.environment_extend scalar scalars member
              (congrFun (sourceAgrees point member) 0) (lands point member)
            have continued :=
              continuationLaw (pairVector point (sourceFunction point)) (lands point member)
                continuationRegion bodySafe ⟨_, enters⟩ (by
                  rw [extended]
                  exact congrArg
                    (Prod.mk (Space.Comparison.ofAtomic firstType (sourceReading point member)))
                    located)
            rw [LawOn.lawMeasure_bindOn source continuation safe sourceSafe measurable bodySafe mass
                firstType result inside
                (Kernel.const firstType.space
                  (Measure.dirac result.space
                    (continuationReading (pairVector point (sourceFunction point))
                      (lands point member))))
                (by
                  rw [sourceDirac]
                  exact Probability.Measure.Measure.ae_dirac_of_point
                    (Syntax.FirstOrder.singleton_measurable firstType _) fun _ => continued.symm),
              sourceDirac, Measure.dirac_bind]
            rfl
          score := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          sumCases := fun scrutinee left right scrutineePAP leftPAP rightPAP => by
            refine ⟨?_, trivial⟩
            intro fragment
            have head := Carrier.PAP.Fragment.sumCases_head fragment
            cases scrutinee with
            | unary op operand =>
                obtain ⟨_, operandFragment, leftFragment, rightFragment⟩ := fragment
                cases op <;>
                  exact code_split_pap _ operand left right operandFragment
                    (scrutineePAP.2 operandFragment) (leftPAP.1 leftFragment)
                    (rightPAP.1 rightFragment)
            | _ => cases head
          superpose := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          mem := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          memRec := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          vmap := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          thunk := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          force := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          promote := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          fail := by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          fix := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          rankFix := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          foldM := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment
          normalizeTotal := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            exact False.elim fragment }

@[trust_claim] theorem fragment_pap {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : phrase.NumericFragment → FragmentPAP phrase :=
  (pap_fragment phrase).1

/-- Every first-order deterministic numeric value is PAP on the reals of its
context's carriers, read through its evaluation. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.value_pap {context : Syntax.Core.Ctx}
    {ty : Syntax.Type.Ty} (scalars : ScalarContext context) (value : context ⊢ ty)
    (fragment : value.NumericFragment) (pure : Syntax.Core.Pure value)
    (output : Carrier.PAP.Output ty) :
    output.PAP scalars.domain
      (fun point member => value.eval Carrier.Base.base pure (scalars.environment point member)) :=
  fragment_pap value fragment scalars pure output

/-- Every first-order deterministic numeric code denotes a partial PAP map: its
law kernel is, at the environment of each point of its context's reals, the
Dirac mass at a reading that is PAP there. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.code_pap {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty} (scalars : ScalarContext context)
    (source : Syntax.Core.Code context grade ty) (fragment : source.NumericFragment)
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    (interpretation : FirstOrderInterpretation environment result source)
    (output : Carrier.PAP.Output ty) :
    ∃ reading : (point : carrier context.length) → scalars.domain point → ty.denote Carrier.Base.base,
      output.PAP scalars.domain reading ∧
        ∀ point member,
          interpretation.kernel (scalars.environment point member) =
            Measure.dirac result.space (reading point member) := by
  obtain ⟨reading, pap, law⟩ := fragment_pap source fragment scalars environment result output
  exact ⟨reading, pap,
    fun point member =>
      (LawOn.kernel_eq_meaningOn interpretation interpretation.safe
          (γ := scalars.environment point member) ⟨_, trivial⟩ rfl).symm.trans
        (law point member _ interpretation.safe ⟨_, trivial⟩ rfl)⟩

end RePPL.Ch.Meaning.Reading.PAP
