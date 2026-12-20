module

public import RePPL.Ch.Meaning.Reads
meta import Trust.Claim

/-! # Interpreting values

The reading of a value maps an environment to a point in the space of its
type. A literal gives a constant map. We interpret an operation by composing
the map for the operation with the readings of its operands.

For a conditional we need a reading of each branch only on the part of the
region where the condition selects it. For a tuple of arguments we collect
their readings into the environment that a primitive uses to determine its
law. -/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Reads

open Probability Probability.QuasiBorel
open Safe (Region)

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- The unit literal denotes the unique point of the unit space. -/
@[trust_claim] theorem unit (region : Region context) :
    Reads (Syntax.Core.Phrase.unit (context := context)) region
      (Hom.constant region.space (Space.Types.space .unit) ()) :=
  ⟨Safe.unit, fun point => Safe.unitOn_apply Safe.unit point⟩

/-- A natural number literal denotes the same natural number in every
environment. -/
@[trust_claim] theorem nat (value : Nat) (region : Region context) :
    Reads (Syntax.Core.Phrase.nat (context := context) value) region
      (Hom.constant region.space (Space.Types.space .nat) value) :=
  ⟨Safe.nat value, fun point => Safe.natOn_apply value (Safe.nat value) point⟩

/-- A Boolean literal denotes its value independently of the environment. -/
@[trust_claim] theorem bool (value : Bool) (region : Region context) :
    Reads (Syntax.Core.Phrase.bool (context := context) value) region
      (Hom.constant region.space (Space.Types.space .bool) value) :=
  ⟨Safe.bool value, fun point => Safe.boolOn_apply value (Safe.bool value) point⟩

/-- An atom literal denotes the same atom throughout the region. -/
@[trust_claim] theorem atom (value : String) (region : Region context) :
    Reads (Syntax.Core.Phrase.atom (context := context) value) region
      (Hom.constant region.space (Space.Types.space .atom) value) :=
  ⟨Safe.atom value, fun point => Safe.atomOn_apply value (Safe.atom value) point⟩

/-- A literal denotes the point determined by its form and value. -/
@[trust_claim] theorem literal {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty)
    (value : form.Carrier) (region : Region context) :
    Reads (Syntax.Core.Phrase.literal (context := context) form value) region
      (Hom.constant region.space (Space.Types.space ty) (Space.Values.literalPoint form value)) :=
  ⟨Safe.literal form value, fun point =>
    Safe.literalOn_apply form value (Safe.literal form value) point⟩

/-- A nullary operation denotes a constant. -/
@[trust_claim] theorem nullary {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result)
    (region : Region context) :
    Reads (Syntax.Core.Phrase.nullary (context := context) op) region
      (Hom.constant region.space (Space.Types.space result) (Space.Operations.nullaryValue op)) :=
  ⟨Safe.nullary op, fun point => Safe.nullaryOn_apply op (Safe.nullary op) point⟩

/-- Apply the unary operation to the value of its operand. -/
@[trust_claim] theorem unary {argument result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp argument result)
    {operand : Syntax.Core.Phrase context (.val argument)}
    {reading : Hom region.space (Space.Types.space argument)}
    (reads : Reads operand region reading) :
    Reads (Syntax.Core.Phrase.unary op operand) region
      (Hom.comp (Space.Operations.unaryValue op) reading) :=
  ⟨Safe.unary op reads.safe, fun point =>
    (Safe.unaryOn_apply op operand (Safe.unary op reads.safe) reads.safe point).trans
      (congrArg (Space.Operations.unaryValue op) (reads.apply reads.safe point))⟩

/-- Apply the binary operation to the values of its operands in the same
environment. -/
@[trust_claim] theorem binary {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result)
    {first : Syntax.Core.Phrase context (.val left)}
    {second : Syntax.Core.Phrase context (.val right)}
    {firstReading : Hom region.space (Space.Types.space left)}
    {secondReading : Hom region.space (Space.Types.space right)}
    (firstReads : Reads first region firstReading)
    (secondReads : Reads second region secondReading) :
    Reads (Syntax.Core.Phrase.binary op first second) region
      (Hom.comp (Space.Operations.binaryValue op) (Space.pair firstReading secondReading)) :=
  ⟨Safe.binary op firstReads.safe secondReads.safe, fun point =>
    (Safe.binaryOn_apply op first second (Safe.binary op firstReads.safe secondReads.safe)
        firstReads.safe secondReads.safe point).trans
      (congrArg (Space.Operations.binaryValue op)
        (Prod.ext (firstReads.apply firstReads.safe point)
          (secondReads.apply secondReads.safe point)))⟩

/-- Inject the value of the argument into the left summand. -/
@[trust_claim] theorem inl {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val left)}
    {reading : Hom region.space (Space.Types.space left)}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.inl (right := right) child) region
      (Hom.comp (Space.inl (Space.Types.space left) (Space.Types.space right)) reading) :=
  ⟨Safe.inl reads.safe, fun point =>
    (Safe.inlOn_apply child (Safe.inl reads.safe) reads.safe point).trans
      (congrArg Sum.inl (reads.apply reads.safe point))⟩

/-- Inject the value of the argument into the right summand. -/
@[trust_claim] theorem inr {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val right)}
    {reading : Hom region.space (Space.Types.space right)}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.inr (left := left) child) region
      (Hom.comp (Space.inr (Space.Types.space left) (Space.Types.space right)) reading) :=
  ⟨Safe.inr reads.safe, fun point =>
    (Safe.inrOn_apply child (Safe.inr reads.safe) reads.safe point).trans
      (congrArg Sum.inr (reads.apply reads.safe point))⟩

/-- Select a branch in each environment using the value of the condition. Each
branch needs a reading only where it is selected. -/
@[trust_claim] theorem ite {result : Syntax.Type.Ty}
    {condition : Syntax.Core.Phrase context (.val .bool)}
    {first second : Syntax.Core.Phrase context (.val result)}
    {conditionReading : Hom region.space (Space.Types.space .bool)}
    {firstReading : Hom (region.restrict (region.holds conditionReading)).space
      (Space.Types.space result)}
    {secondReading : Hom
      (region.restrict (Measure.Set.complement (region.holds conditionReading))).space
      (Space.Types.space result)}
    (conditionReads : Reads condition region conditionReading)
    (firstReads : Reads first (region.restrict (region.holds conditionReading)) firstReading)
    (secondReads : Reads second
      (region.restrict (Measure.Set.complement (region.holds conditionReading))) secondReading) :
    Reads (Syntax.Core.Phrase.ite condition first second) region
      (Hom.cases (region.holds_measurable conditionReading)
        (Hom.comp firstReading (region.restrictMap (region.holds conditionReading)))
        (Hom.comp secondReading
          (region.restrictMap (Measure.Set.complement (region.holds conditionReading))))) := by
  obtain ⟨conditionSafe, conditionSame⟩ := conditionReads
  obtain rfl : conditionReading = Safe.meaningOn condition region conditionSafe :=
    Hom.ext fun point => (conditionSame point).symm
  obtain ⟨firstSafe, firstSame⟩ := firstReads
  obtain rfl : firstReading = Safe.meaningOn first _ firstSafe :=
    Hom.ext fun point => (firstSame point).symm
  obtain ⟨secondSafe, secondSame⟩ := secondReads
  obtain rfl : secondReading = Safe.meaningOn second _ secondSafe :=
    Hom.ext fun point => (secondSame point).symm
  exact ⟨Safe.iteOn conditionSafe firstSafe secondSafe, fun point =>
    Safe.iteOn_apply condition first second _ conditionSafe firstSafe secondSafe point⟩

/-- Read the branch selected by the scrutinee at each point of the region. -/
@[trust_claim] theorem valueSumCases {left right result : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.val result)}
    {second : Syntax.Core.Phrase (right :: context) (.val result)}
    {scrutineeReading : Hom region.space (Space.Types.space (.sum left right))}
    {firstReading : Hom (region.leftCases scrutineeReading).space (Space.Types.space result)}
    {secondReading : Hom (region.rightCases scrutineeReading).space (Space.Types.space result)}
    (scrutineeReads : Reads scrutinee region scrutineeReading)
    (firstReads : Reads first (region.leftCases scrutineeReading) firstReading)
    (secondReads : Reads second (region.rightCases scrutineeReading) secondReading) :
    Reads (Syntax.Core.Phrase.valueSumCases scrutinee first second) region
      (Hom.cases (Hom.leftRegion_measurable scrutineeReading)
        (Hom.comp firstReading (region.leftCasesMap scrutineeReading))
        (Hom.comp secondReading (region.rightCasesMap scrutineeReading))) := by
  obtain ⟨scrutineeSafe, scrutineeSame⟩ := scrutineeReads
  obtain rfl : scrutineeReading = Safe.meaningOn scrutinee region scrutineeSafe :=
    Hom.ext fun point => (scrutineeSame point).symm
  obtain ⟨firstSafe, firstSame⟩ := firstReads
  obtain rfl : firstReading = Safe.meaningOn first _ firstSafe :=
    Hom.ext fun point => (firstSame point).symm
  obtain ⟨secondSafe, secondSame⟩ := secondReads
  obtain rfl : secondReading = Safe.meaningOn second _ secondSafe :=
    Hom.ext fun point => (secondSame point).symm
  exact ⟨Safe.valueSumCasesOn scrutineeSafe firstSafe secondSafe, fun point =>
    Safe.valueSumCasesOn_apply scrutinee first second _ scrutineeSafe firstSafe secondSafe point⟩

/-- Compare the atoms denoted by the two expressions. -/
@[trust_claim] theorem atomEq {left right : Syntax.Core.Phrase context (.val .atom)}
    {leftReading rightReading : Hom region.space (Space.Types.space .atom)}
    (leftReads : Reads left region leftReading) (rightReads : Reads right region rightReading) :
    Reads (Syntax.Core.Phrase.atomEq left right) region
      (Hom.comp Space.Atoms.atomEq (Space.pair leftReading rightReading)) :=
  ⟨Safe.atomEq leftReads.safe rightReads.safe, fun point =>
    (Safe.atomEqOn_apply left right (Safe.atomEq leftReads.safe rightReads.safe)
        leftReads.safe rightReads.safe point).trans
      (congrArg Space.Atoms.atomEq
        (Prod.ext (leftReads.apply leftReads.safe point)
          (rightReads.apply rightReads.safe point)))⟩

/-- Compute with the indices denoted by the operands. -/
@[trust_claim] theorem indexArith {n m : Nat} (op : Syntax.Core.IndexArith)
    {left : Syntax.Core.Phrase context (.val (.index [n]))}
    {right : Syntax.Core.Phrase context (.val (.index [m]))}
    {leftReading : Hom region.space (Space.Types.space (.index [n]))}
    {rightReading : Hom region.space (Space.Types.space (.index [m]))}
    (leftReads : Reads left region leftReading) (rightReads : Reads right region rightReading) :
    Reads (Syntax.Core.Phrase.indexArith op left right) region
      (Hom.comp (Space.Atoms.indexArith op) (Space.pair leftReading rightReading)) :=
  ⟨Safe.indexArith op leftReads.safe rightReads.safe, fun point =>
    (Safe.indexArithOn_apply op left right (Safe.indexArith op leftReads.safe rightReads.safe)
        leftReads.safe rightReads.safe point).trans
      (congrArg (Space.Atoms.indexArith op)
        (Prod.ext (leftReads.apply leftReads.safe point)
          (rightReads.apply rightReads.safe point)))⟩

/-- Apply the reduction to the tensor denoted by its argument. -/
@[trust_claim] theorem reduce {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (op : Syntax.Core.Reduction) (numeric : Syntax.Core.Numeric element)
    {child : Syntax.Core.Phrase context (.val (.tensor shape element))}
    {reading : Hom region.space (Space.Types.space (.tensor shape element))}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.reduce op numeric child) region
      (Hom.comp (Space.Operations.reduce shape op numeric) reading) :=
  ⟨Safe.reduce op numeric reads.safe, fun point =>
    (Safe.reduceOn_apply op numeric child (Safe.reduce op numeric reads.safe) reads.safe
        point).trans
      (congrArg (Space.Operations.reduce shape op numeric) (reads.apply reads.safe point))⟩

/-- An empty tuple of arguments supplies the empty environment. -/
@[trust_claim] theorem argsNil (region : Region context) :
    Reads (Syntax.Core.Phrase.argsNil (context := context)) region
      (Space.terminate region.space) :=
  ⟨Safe.argsNil, fun point => Safe.argsNilOn_apply Safe.argsNil point⟩

/-- Pair the first argument's value with the environment supplied by the
remaining arguments. -/
@[trust_claim] theorem argsCons {ty : Syntax.Type.Ty} {types : List Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val ty)}
    {rest : Syntax.Core.Phrase context (.args types)}
    {firstReading : Hom region.space (Space.Types.space ty)}
    {restReading : Hom region.space (Space.Types.environment types)}
    (firstReads : Reads first region firstReading) (restReads : Reads rest region restReading) :
    Reads (Syntax.Core.Phrase.argsCons first rest) region
      (Space.pair firstReading restReading) :=
  ⟨Safe.argsCons firstReads.safe restReads.safe, fun point =>
    (Safe.argsConsOn_apply first rest (Safe.argsCons firstReads.safe restReads.safe)
        firstReads.safe restReads.safe point).trans
      (Prod.ext (firstReads.apply firstReads.safe point)
        (restReads.apply restReads.safe point))⟩

end RePPL.Ch.Meaning.Reads
