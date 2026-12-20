module

public import RePPL.Ch.Meaning.Safe.List
public import RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim
-- seal owner: the rules read the sealed semantics' bodies.
import all RePPL.Ch.Meaning.Safe.Core
import all RePPL.Ch.Meaning.Safe.Meaning

/-!
# The global meaning at the value constructs

The safety rules and the constructs' readings on a region live with `Safe`
itself. These are the global meaning's equations at the same constructs, and
the reading of `fail` on a region. Each takes each child's safety as its own
argument, never the parent's proof read at the child's type, so a statement
that uses them checks without reading `Safe` through `denoteOn`
(`ret_everywhere_of`, `lift_ret_apply`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Rules

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- The empty list everywhere is the empty list. -/
@[trust_claim] theorem listNil_apply {element : Syntax.Type.Ty}
    (safe : Safe (Syntax.Core.Phrase.listNil (context := context) (element := element))
      Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.listNil (context := context) (element := element)) safe
        input = FirstOrder.List.encode [] :=
  List.listNilOn_apply safe (Region.everywhere context input)

/-- A list cell everywhere is its head's meaning before its tail's. -/
@[trust_claim] theorem listCons_apply {element : Syntax.Type.Ty}
    (head : Syntax.Core.Phrase context (.val element))
    (tail : Syntax.Core.Phrase context (.val (.list element)))
    (safe : Safe (Syntax.Core.Phrase.listCons head tail) Measure.Set.univ)
    (headSafe : Safe head Measure.Set.univ) (tailSafe : Safe tail Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.listCons head tail) safe input =
      FirstOrder.List.encode (Meaning.meaning head headSafe input ::
        FirstOrder.List.decode (Meaning.meaning tail tailSafe input)) :=
  List.listConsOn_apply head tail safe headSafe tailSafe (Region.everywhere context input)

/-- A natural literal everywhere is its value. -/
@[trust_claim] theorem nat_apply (value : Nat)
    (safe : Safe (Syntax.Core.Phrase.nat (context := context) value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.nat (context := context) value) safe input = value :=
  (rfl)

/-- The unit literal everywhere is the unit point. -/
@[trust_claim] theorem unit_apply
    (safe : Safe (Syntax.Core.Phrase.unit (context := context)) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.unit (context := context)) safe input = () :=
  (rfl)

/-- A boolean literal everywhere is its value. -/
@[trust_claim] theorem bool_apply (value : Bool)
    (safe : Safe (Syntax.Core.Phrase.bool (context := context) value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.bool (context := context) value) safe input = value :=
  (rfl)

@[trust_claim] theorem literal_apply {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty)
    (value : form.Carrier)
    (safe : Safe (Syntax.Core.Phrase.literal (context := context) form value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.literal (context := context) form value) safe input =
      Space.Values.literalPoint form value :=
  (rfl)

/-- An atom literal everywhere is its value. -/
@[trust_claim] theorem atom_apply (value : String)
    (safe : Safe (Syntax.Core.Phrase.atom (context := context) value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.atom (context := context) value) safe input = value :=
  (rfl)

@[trust_claim] theorem nullary_apply {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result)
    (safe : Safe (Syntax.Core.Phrase.nullary (context := context) op) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.nullary (context := context) op) safe input =
      Space.Operations.nullaryValue op :=
  (rfl)

/-- An atom comparison everywhere compares its operands' meanings. -/
@[trust_claim] theorem atomEq_apply (left : Syntax.Core.Phrase context (.val .atom))
    (right : Syntax.Core.Phrase context (.val .atom))
    (safe : Safe (Syntax.Core.Phrase.atomEq left right) Measure.Set.univ)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.atomEq left right) safe input =
      Space.Atoms.atomEq
        (Meaning.meaning left leftSafe input, Meaning.meaning right rightSafe input) :=
  (rfl)

/-- An index comparison everywhere compares its operands' meanings. -/
@[trust_claim] theorem indexEq_apply {shape : Syntax.Type.Shape}
    (left : Syntax.Core.Phrase context (.val (.index shape)))
    (right : Syntax.Core.Phrase context (.val (.index shape)))
    (safe : Safe (Syntax.Core.Phrase.indexEq left right) Measure.Set.univ)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.indexEq left right) safe input =
      Space.Atoms.indexEq shape
        (Meaning.meaning left leftSafe input, Meaning.meaning right rightSafe input) :=
  (rfl)

/-- Index arithmetic everywhere combines its operands' meanings. -/
@[trust_claim] theorem indexArith_apply {n m : Nat} (op : Syntax.Core.IndexArith)
    (left : Syntax.Core.Phrase context (.val (.index [n])))
    (right : Syntax.Core.Phrase context (.val (.index [m])))
    (safe : Safe (Syntax.Core.Phrase.indexArith op left right) Measure.Set.univ)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.indexArith op left right) safe input =
      Space.Atoms.indexArith op
        (Meaning.meaning left leftSafe input, Meaning.meaning right rightSafe input) :=
  (rfl)

/-- A left injection everywhere injects its child's meaning. -/
@[trust_claim] theorem inl_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val left))
    (safe : Safe (Syntax.Core.Phrase.inl (right := right) child) Measure.Set.univ)
    (childSafe : Safe child Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.inl (right := right) child) safe input =
      Sum.inl (Meaning.meaning child childSafe input) :=
  (rfl)

/-- A right injection everywhere injects its child's meaning. -/
@[trust_claim] theorem inr_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val right))
    (safe : Safe (Syntax.Core.Phrase.inr (left := left) child) Measure.Set.univ)
    (childSafe : Safe child Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.inr (left := left) child) safe input =
      Sum.inr (Meaning.meaning child childSafe input) :=
  (rfl)

/-- A tensor read everywhere applies its tensor's meaning to its coordinate's. -/
@[trust_claim] theorem tensorIndex_apply {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (tensor : Syntax.Core.Phrase context (.val (.tensor shape element)))
    (index : Syntax.Core.Phrase context (.val (.index shape)))
    (safe : Safe (Syntax.Core.Phrase.tensorIndex tensor index) Measure.Set.univ)
    (tensorSafe : Safe tensor Measure.Set.univ) (indexSafe : Safe index Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.tensorIndex tensor index) safe input =
      Meaning.meaning tensor tensorSafe input (Meaning.meaning index indexSafe input) :=
  (rfl)

/-- A tensor contraction everywhere contracts its operands' meanings. -/
@[trust_claim] theorem dotGeneral_apply {lhsShape rhsShape outShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (spec : Syntax.Core.DotGeneralSpec)
    (numeric : Syntax.Core.Numeric element)
    (valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape))
    (lhs : Syntax.Core.Phrase context (.val (.tensor lhsShape element)))
    (rhs : Syntax.Core.Phrase context (.val (.tensor rhsShape element)))
    (safe : Safe (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) Measure.Set.univ)
    (lhsSafe : Safe lhs Measure.Set.univ) (rhsSafe : Safe rhs Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.dotGeneral spec numeric valid lhs rhs) safe input =
      Space.Operations.dotGeneral spec numeric valid.down
        (Meaning.meaning lhs lhsSafe input, Meaning.meaning rhs rhsSafe input) :=
  (rfl)

/-- A sparse additive tensor update everywhere scatters its updates into its base tensor. -/
@[trust_claim] theorem scatterAdd_apply {targetShape updateShape : Syntax.Type.Shape}
    {element : Syntax.Type.Ty} (numeric : Syntax.Core.Numeric element)
    (baseTensor : Syntax.Core.Phrase context (.val (.tensor targetShape element)))
    (indices : Syntax.Core.Phrase context (.val (.tensor updateShape (.index targetShape))))
    (updates : Syntax.Core.Phrase context (.val (.tensor updateShape element)))
    (safe : Safe (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) Measure.Set.univ)
    (baseSafe : Safe baseTensor Measure.Set.univ) (indicesSafe : Safe indices Measure.Set.univ)
    (updatesSafe : Safe updates Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.scatterAdd numeric baseTensor indices updates) safe input =
      Space.Operations.scatterAdd numeric
        (Meaning.meaning baseTensor baseSafe input,
          (Meaning.meaning indices indicesSafe input, Meaning.meaning updates updatesSafe input)) :=
  (rfl)

/-- A first projection everywhere is the first component of its pair's meaning. -/
@[trust_claim] theorem projectFirst_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right)))
    (safe : Safe (Syntax.Core.Phrase.projectFirst child) Measure.Set.univ)
    (childSafe : Safe child Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.projectFirst child) safe input =
      (Meaning.meaning child childSafe input).1 :=
  (rfl)

/-- A second projection everywhere is the second component of its pair's meaning. -/
@[trust_claim] theorem projectSecond_apply {left right : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.product left right)))
    (safe : Safe (Syntax.Core.Phrase.projectSecond child) Measure.Set.univ)
    (childSafe : Safe child Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.projectSecond child) safe input =
      (Meaning.meaning child childSafe input).2 :=
  (rfl)

/-- A pair everywhere pairs its components' meanings. -/
@[trust_claim] theorem pair_apply {left right : Syntax.Type.Ty}
    (first : Syntax.Core.Phrase context (.val left))
    (second : Syntax.Core.Phrase context (.val right))
    (safe : Safe (Syntax.Core.Phrase.pair first second) Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.pair first second) safe input =
      (Meaning.meaning first firstSafe input, Meaning.meaning second secondSafe input) :=
  (rfl)

/-- A fold everywhere folds its tree's meaning under its algebra's. -/
@[trust_claim] theorem fold_apply {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {results : List Syntax.Type.Ty} {sort : Nat}
    (algebra : Syntax.Core.Phrase context (.val (Syntax.Type.Ty.algebra fields results)))
    (tree : Syntax.Core.Phrase context (.val (.data children fields sort)))
    (safe : Safe (Syntax.Core.Phrase.fold algebra tree ⟨rfl⟩) Measure.Set.univ)
    (algebraSafe : Safe algebra Measure.Set.univ) (treeSafe : Safe tree Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.fold algebra tree ⟨rfl⟩) safe input =
      Space.Data.fold fields results sort
        (Meaning.meaning tree treeSafe input, Meaning.meaning algebra algebraSafe input) :=
  (rfl)

/-- An argument tuple everywhere pairs its first argument's meaning with the
rest's. -/
@[trust_claim] theorem argsCons_apply {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    (first : Syntax.Core.Phrase context (.val ty)) (rest : Syntax.Core.Phrase context (.args types))
    (safe : Safe (Syntax.Core.Phrase.argsCons first rest) Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.argsCons first rest) safe input =
      (Meaning.meaning first firstSafe input, Meaning.meaning rest restSafe input) :=
  (rfl)

@[trust_claim] theorem score_apply (weight : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (safe : Safe (Syntax.Core.Phrase.score weight) Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.score weight) safe input =
      Space.Primitive.scoreValue (Meaning.meaning weight weightSafe input) :=
  (rfl)

/-- A primitive call everywhere is the primitive's law at its arguments' meaning. -/
@[trust_claim] theorem prim_apply (primitive : Syntax.Core.Prim)
    (arguments : Syntax.Core.Phrase context (.args primitive.parameters))
    (safe : Safe (Syntax.Core.Phrase.prim primitive arguments) Measure.Set.univ)
    (argumentsSafe : Safe arguments Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.prim primitive arguments) safe input =
      Space.Primitive.primitiveValue primitive (Meaning.meaning arguments argumentsSafe input) :=
  (rfl)

/-- A return everywhere is the Dirac law of its value's meaning. -/
@[trust_claim] theorem ret_everywhere_of {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val ty))
    (safe : Safe (Syntax.Core.Phrase.ret value) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.ret value) safe input =
      Space.Monad.Laws.unit .prob _ (Meaning.meaning value valueSafe input) :=
  (rfl)

theorem require_everywhere_of {ty : Syntax.Type.Ty}
    (requirement : Syntax.Core.ExecutionRequirement ty) (value : Syntax.Core.Val context ty)
    (safe : Safe (Syntax.Core.Code.require requirement value) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Code.require requirement value) safe input =
      Space.Monad.Laws.unit .prob _ (Meaning.meaning value valueSafe input) :=
  (Meaning.meaning_apply _ _ input).trans
    ((requireOn_apply requirement value safe valueSafe ⟨input, trivial⟩).trans
      (congrArg (Space.Monad.Laws.unit .prob _) (Meaning.meaning_apply value valueSafe input).symm))

/-- A lifted return everywhere is the s-finite Dirac law of its value's meaning. -/
@[trust_claim] theorem lift_ret_apply {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val ty))
    (safe : Safe (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) safe input =
      SFinite.unit (Space.Types.space ty) (Meaning.meaning value valueSafe input) :=
  Meaning.lift_ret_at value safe input

end RePPL.Ch.Meaning.Safe.Rules


namespace RePPL.Ch.Meaning

open Probability Probability.QuasiBorel


@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.ite {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {condition : Syntax.Core.Phrase context (.val .bool)}
    {left right : Syntax.Core.Phrase context (.val ty)}
    (conditionSafe : Safe condition Measure.Set.univ) (leftSafe : Safe left Measure.Set.univ)
    (rightSafe : Safe right Measure.Set.univ) :
    Safe (Syntax.Core.Phrase.ite condition left right) Measure.Set.univ :=
  Safe.iteOn conditionSafe (Safe.safe_restrict left (fun _ _ => trivial) leftSafe)
    (Safe.safe_restrict right (fun _ _ => trivial) rightSafe)


@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.valueSumCases {context : Syntax.Core.Ctx} {left right ty : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.val ty)}
    {second : Syntax.Core.Phrase (right :: context) (.val ty)}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) :
    Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) Measure.Set.univ :=
  Safe.valueSumCasesOn scrutineeSafe (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
    (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)


end RePPL.Ch.Meaning
