module

public import RePPL.Ch.Meaning.Reads
meta import Trust.Claim

/-!
# Readings of value constructs

Literals read as constants, operations as their value morphism at their
operands' readings, injections as the sum's injections, and a conditional or a
value case split as the cases of its branches' readings, each branch read on
the part of the region that selects it. An argument tuple reads as the
environment of its arguments' readings, which is what a primitive call reads
its law at.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Reads

open Probability Probability.QuasiBorel
open Safe (Region)

variable {context : Syntax.Core.Ctx} {region : Region context}

/-- UNIT. The unit literal reads as the unit point. -/
@[trust_claim] theorem unit (region : Region context) :
    Reads (Syntax.Core.Phrase.unit (context := context)) region
      (Hom.constant region.space (Space.Types.space .unit) ()) :=
  ⟨Safe.unit, fun point => Safe.unitOn_apply Safe.unit point⟩

/-- NATURAL. A natural literal reads as its value. -/
@[trust_claim] theorem nat (value : Nat) (region : Region context) :
    Reads (Syntax.Core.Phrase.nat (context := context) value) region
      (Hom.constant region.space (Space.Types.space .nat) value) :=
  ⟨Safe.nat value, fun point => Safe.natOn_apply value (Safe.nat value) point⟩

/-- BOOLEAN. A boolean literal reads as its value. -/
@[trust_claim] theorem bool (value : Bool) (region : Region context) :
    Reads (Syntax.Core.Phrase.bool (context := context) value) region
      (Hom.constant region.space (Space.Types.space .bool) value) :=
  ⟨Safe.bool value, fun point => Safe.boolOn_apply value (Safe.bool value) point⟩

/-- ATOM. An atom literal reads as its value. -/
@[trust_claim] theorem atom (value : String) (region : Region context) :
    Reads (Syntax.Core.Phrase.atom (context := context) value) region
      (Hom.constant region.space (Space.Types.space .atom) value) :=
  ⟨Safe.atom value, fun point => Safe.atomOn_apply value (Safe.atom value) point⟩

/-- LITERAL. A literal reads as its form's point. -/
@[trust_claim] theorem literal {ty : Syntax.Type.Ty} (form : Syntax.Core.LiteralForm .top ty)
    (value : form.Carrier) (region : Region context) :
    Reads (Syntax.Core.Phrase.literal (context := context) form value) region
      (Hom.constant region.space (Space.Types.space ty) (Space.Values.literalPoint form value)) :=
  ⟨Safe.literal form value, fun point =>
    Safe.literalOn_apply form value (Safe.literal form value) point⟩

/-- NULLARY. A nullary operation reads as its value. -/
@[trust_claim] theorem nullary {result : Syntax.Type.Ty} (op : Syntax.Core.NullaryOp result)
    (region : Region context) :
    Reads (Syntax.Core.Phrase.nullary (context := context) op) region
      (Hom.constant region.space (Space.Types.space result) (Space.Operations.nullaryValue op)) :=
  ⟨Safe.nullary op, fun point => Safe.nullaryOn_apply op (Safe.nullary op) point⟩

/-- UNARY. A unary operation reads as its value at its operand's reading. -/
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

/-- BINARY. A binary operation reads as its value at its operands' readings. -/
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

/-- LEFT. A left injection reads as the sum's left injection of its child's
reading. -/
@[trust_claim] theorem inl {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val left)}
    {reading : Hom region.space (Space.Types.space left)}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.inl (right := right) child) region
      (Hom.comp (Space.inl (Space.Types.space left) (Space.Types.space right)) reading) :=
  ⟨Safe.inl reads.safe, fun point =>
    (Safe.inlOn_apply child (Safe.inl reads.safe) reads.safe point).trans
      (congrArg Sum.inl (reads.apply reads.safe point))⟩

/-- RIGHT. A right injection reads as the sum's right injection of its child's
reading. -/
@[trust_claim] theorem inr {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val right)}
    {reading : Hom region.space (Space.Types.space right)}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.inr (left := left) child) region
      (Hom.comp (Space.inr (Space.Types.space left) (Space.Types.space right)) reading) :=
  ⟨Safe.inr reads.safe, fun point =>
    (Safe.inrOn_apply child (Safe.inr reads.safe) reads.safe point).trans
      (congrArg Sum.inr (reads.apply reads.safe point))⟩

/-- CONDITIONAL. A conditional reads, at each point, as the reading of the
branch its condition's reading selects there. Each branch reads on the part of
the region that selects it. -/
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

/-- VALUE CASES. A value case split reads, at each point, as the reading of the
branch its scrutinee's reading selects there. -/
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

/-- ATOM EQUALITY. A comparison of atoms compares their readings. -/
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

/-- INDEX ARITHMETIC. Arithmetic on indices combines their readings. -/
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

/-- REDUCTION. A reduction reduces its tensor's reading. -/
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

/-- NO ARGUMENTS. The empty argument tuple reads as the empty environment. -/
@[trust_claim] theorem argsNil (region : Region context) :
    Reads (Syntax.Core.Phrase.argsNil (context := context)) region
      (Space.terminate region.space) :=
  ⟨Safe.argsNil, fun point => Safe.argsNilOn_apply Safe.argsNil point⟩

/-- ARGUMENTS. An argument tuple reads as its first argument's reading paired
with the rest's. -/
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
