module
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Meaning.FirstOrder.MemoCache
public import RePPL.Ch.Meaning.FirstOrder.MemoProduct
public import RePPL.Ch.Meaning.Safe.List
public import RePPL.Ch.Meaning.Safe.Meaning
-- seal owner: proves the sealed meaning's laws from its body.
import all RePPL.Ch.Meaning.Safe.Core
import all RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim

/-!
# Value and memo laws of the global meaning

The global meanings of values and memo tables read structurally. A list fold
folds its step's meaning over its list's from its initial value's
(`listFold_apply`), a list view splits its list's head from its tail, and a
conditional is the branch its condition selects (`ite_apply`). A memo
table is the selected memo construction of its body's global meaning
(`mem_apply`): the finite table at a finite key and the product law at a
first-order result.

Each law takes its children's safety as its own arguments, never as
projections of the parent's, so its statement checks at reducible
transparency and rewrites with it check their motives.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Values

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx}

/-- A function is safe everywhere when its body is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.lam {argument result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (argument :: context) (.val result)}
    (bodySafe : Safe body Measure.Set.univ) : Safe (Syntax.Core.Phrase.lam body) Measure.Set.univ :=
  safe_restrict (larger := Measure.Set.univ) (smaller := Region.extend Measure.Set.univ argument)
    body (fun _ _ => trivial) bodySafe

/-- A function everywhere, applied to a value, is its body's global meaning at
the value beside the environment. -/
@[trust_claim] theorem lam_apply {argument result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (argument :: context) (.val result))
    (safe : Safe (Syntax.Core.Phrase.lam body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (value : (Space.Types.space argument).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.lam body) safe input value =
      Meaning.meaning body bodySafe (value, input) := by
  have extended : Safe body (Region.extend Measure.Set.univ argument) := safe
  exact Meaning.meaningOn_eq_meaning body bodySafe extended
    (Region.extendMap Measure.Set.univ argument (value, Region.everywhere context input))

/-- An application everywhere applies its function's meaning to its
argument's. -/
@[trust_claim] theorem app_apply {argument result : Syntax.Type.Ty}
    (function : Syntax.Core.Phrase context (.val (.arrow argument result)))
    (value : Syntax.Core.Phrase context (.val argument))
    (safe : Safe (Syntax.Core.Phrase.app function value) Measure.Set.univ)
    (functionSafe : Safe function Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.app function value) safe input =
      Meaning.meaning function functionSafe input (Meaning.meaning value valueSafe input) :=
  (rfl)

/-- A suspended computation everywhere is its body's law. -/
@[trust_claim] theorem thunk_apply {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.thunk body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.thunk body) safe input =
      Meaning.meaning body bodySafe input :=
  (rfl)

/-- Forcing a suspension everywhere is the suspended law. -/
@[trust_claim] theorem force_apply {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase context (.val (.thunk grade result)))
    (safe : Safe (Syntax.Core.Phrase.force child) Measure.Set.univ)
    (childSafe : Safe child Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.force child) safe input =
      Meaning.meaning child childSafe input :=
  (rfl)

/-- A list fold everywhere folds the step's meaning over the list's, from the
initial value's. -/
@[trust_claim] theorem listFold_apply {element result : Syntax.Type.Ty}
    (step : context ⊢ element → result → result) (initial : context ⊢ result)
    (values : context ⊢ List element)
    (safe : Safe (Syntax.Core.Phrase.listFold step initial values) Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.listFold step initial values) safe input =
      (FirstOrder.List.decode (Meaning.meaning values valuesSafe input)).foldr
        (fun head rest => Meaning.meaning step stepSafe input head rest)
        (Meaning.meaning initial initialSafe input) :=
  List.listFoldOn_apply step initial values safe stepSafe initialSafe valuesSafe ⟨input, trivial⟩

/-- A list view everywhere splits its list's meaning into head and tail. -/
@[trust_claim] theorem listView_apply {element : Syntax.Type.Ty} (values : context ⊢ List element)
    (safe : Safe (Syntax.Core.Phrase.listView values) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.listView values) safe input =
      (match FirstOrder.List.decode (Meaning.meaning values valuesSafe input) with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, FirstOrder.List.encode tail)) :=
  List.listViewOn_apply values safe valuesSafe ⟨input, trivial⟩

/-- A conditional everywhere is the branch its condition selects. -/
@[trust_claim] theorem ite_apply {ty : Syntax.Type.Ty}
    (condition : Syntax.Core.Phrase context (.val .bool))
    (left right : Syntax.Core.Phrase context (.val ty))
    (safe : Safe (Syntax.Core.Phrase.ite condition left right) Measure.Set.univ)
    (conditionSafe : Safe condition Measure.Set.univ) (leftSafe : Safe left Measure.Set.univ)
    (rightSafe : Safe right Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.ite condition left right) safe input =
      cond (Meaning.meaning condition conditionSafe input) (Meaning.meaning left leftSafe input)
        (Meaning.meaning right rightSafe input) := by
  refine (Region.holds_choose (region := Measure.Set.univ)
      (globalTag := Meaning.meaning condition conditionSafe)
      (globalThen := Meaning.meaning left leftSafe) (globalElse := Meaning.meaning right rightSafe)
      (Region.everywhere context input) rfl
      (fun inner => Meaning.meaningOn_eq_meaning left leftSafe _ inner)
      (fun inner => Meaning.meaningOn_eq_meaning right rightSafe _ inner)).trans
    ?_
  show (match Meaning.meaning condition conditionSafe input with
    | true => Meaning.meaning left leftSafe input
    | false => Meaning.meaning right rightSafe input) = _
  cases Meaning.meaning condition conditionSafe input <;> rfl

/-- Appending one entry everywhere appends its meaning to the list's. -/
@[trust_claim] theorem appendAt_apply {element : Syntax.Type.Ty}
    (values : Syntax.Core.Val context (.list element)) (entry : Syntax.Core.Val context element)
    (safe : Safe (FirstOrder.MemoCache.appendAt values entry) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (entrySafe : Safe entry Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (FirstOrder.MemoCache.appendAt values entry) safe input =
      FirstOrder.List.encode (List.append
        (FirstOrder.List.decode (Meaning.meaning values valuesSafe input))
        [Meaning.meaning entry entrySafe input]) := by
  let step : Syntax.Core.Val context (.arrow element (.arrow (.list element) (.list element))) :=
    .lam (.lam (.listCons (.var (.tail .head)) (.var .head)))
  have stepSafe : Safe step Measure.Set.univ := safe.listFold_step
  have initialSafe : Safe (Syntax.Core.Phrase.listCons entry Syntax.Core.Phrase.listNil)
      Measure.Set.univ := safe.listFold_initial
  have initialEq : Meaning.meaning (Syntax.Core.Phrase.listCons entry Syntax.Core.Phrase.listNil)
        initialSafe input = FirstOrder.List.encode [Meaning.meaning entry entrySafe input] := by
    have cell := List.listConsOn_apply entry Syntax.Core.Phrase.listNil initialSafe entrySafe
      Safe.listNil (Region.everywhere context input)
    rw [List.listNilOn_apply, FirstOrder.List.decode_encode] at cell
    exact cell
  have stepEq : ∀ head rest,
      Meaning.meaning step stepSafe input head rest =
        FirstOrder.List.encode (head :: FirstOrder.List.decode rest) := by
    intro head rest
    exact List.listConsOn_apply (.var (.tail .head)) (.var .head) stepSafe.lam_body.lam_body
      (Safe.var _) (Safe.var _) ⟨(rest, (head, input)), trivial⟩
  refine (listFold_apply step _ values safe stepSafe initialSafe valuesSafe input).trans ?_
  rw [initialEq]
  generalize FirstOrder.List.decode (Meaning.meaning values valuesSafe input) = list
  induction list with
  | nil => rfl
  | cons head tail induction =>
      simp only [List.foldr_cons]
      rw [stepEq, induction, FirstOrder.List.decode_encode]
      rfl

/-- A memo table is safe everywhere when its body is and its result admits a
memo law. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.mem {key τ : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) {body : Syntax.Core.Code (key :: context) .prob τ}
    (bodySafe : Safe body Measure.Set.univ) (evidence : Space.Memo.MemoResult keyEvidence τ) :
    Safe (Syntax.Core.Code.mem keyEvidence body) Measure.Set.univ :=
  And.intro (safe_restrict body (fun _ _ => trivial) bodySafe) evidence

/-- A finite memo table is safe everywhere when its body is.

`finite` supplies a finite enumeration of keys. For each key and outer
environment, `bodySafe` provides a probability law for the table entry.
There is no first-order restriction on the result type in this finite-key
construction. `Safe` is semantic definedness, and the resulting memo value
is a random function with one shared sampled value per key. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.mem_finite {key τ : Syntax.Type.Ty}
    (finite : Surface.Derived.Memo.FiniteKey key) {body : Syntax.Core.Code (key :: context) .prob τ}
    (bodySafe : Safe body Measure.Set.univ) :
    Safe (Syntax.Core.Code.mem finite.key body) Measure.Set.univ :=
  Safe.mem finite.key bodySafe (by simp only [Space.Memo.MemoResult, Space.Memo.finiteKey?_key])

/-- A memo table of a first-order result is safe everywhere when its body is.

`keyEvidence` provides a countable encoding of keys. `resultEvidence`
requires a first-order result type, whose interpreted values have the
standard-Borel structure used to construct a countable product law.
`bodySafe` supplies a probability law at every key and outer environment.
The result certifies the semantic meaning of the random memoized function. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.mem_firstOrder {key τ : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) {body : Syntax.Core.Code (key :: context) .prob τ}
    (bodySafe : Safe body Measure.Set.univ) (resultEvidence : Syntax.FirstOrder τ) :
    Safe (Syntax.Core.Code.mem keyEvidence body) Measure.Set.univ :=
  Safe.mem keyEvidence bodySafe (Space.Memo.MemoResult.firstOrder keyEvidence resultEvidence)

/-- A memo table everywhere is the selected memo construction of its body's
global meaning. -/
@[trust_claim] theorem mem_apply {key τ : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (body : Syntax.Core.Code (key :: context) .prob τ)
    (safe : Safe (Syntax.Core.Code.mem keyEvidence body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (evidence : Space.Memo.MemoResult keyEvidence τ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Code.mem keyEvidence body) safe input =
      Space.Memo.selectedMemValue keyEvidence evidence (Meaning.meaning body bodySafe) input := by
  have extended : Safe body (Region.extend Measure.Set.univ key) := safe.1
  exact Space.Memo.selectedMemValue_congr_at (leftInput := Region.everywhere context input)
    keyEvidence evidence
    (Hom.comp (meaningOn body _ extended) (Region.extendMap Measure.Set.univ key))
    (Meaning.meaning body bodySafe) fun _ => Meaning.meaningOn_eq_meaning body bodySafe extended _

/-- A finite memo table everywhere is the finite table of its body's global
meaning.

`finite` supplies a finite enumeration of keys, and `bodySafe` makes the
probability body meaningful at every key and outer environment. The right
side samples the entries independently and returns their lookup function.
Repeated lookup of a key uses the same sampled entry. The equality is between
the global laws of these functions, with no first-order result premise. -/
@[trust_claim] theorem mem_finite {key τ : Syntax.Type.Ty}
    (finite : Surface.Derived.Memo.FiniteKey key) (body : Syntax.Core.Code (key :: context) .prob τ)
    (bodySafe : Safe body Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Code.mem finite.key body) (Safe.mem_finite finite bodySafe) =
      Space.Memo.finiteMemValue finite (Meaning.meaning body bodySafe) :=
  Hom.ext fun input =>
    (mem_apply finite.key body _ bodySafe
        (by simp only [Space.Memo.MemoResult, Space.Memo.finiteKey?_key]) input).trans
      (congrArg (fun value => Hom.toFun value input)
        (Space.Memo.selectedMemValue_finite finite _ (Meaning.meaning body bodySafe)))

/-- A memo table of a first-order result everywhere is the product memo law of
its body's global meaning.

`keyEvidence` gives a countable encoding of keys, and `resultEvidence`
identifies a first-order result type. `bodySafe` makes the probability body
meaningful at every key and outer environment. `Countable.memValue` constructs
the product law of independent entries and returns their lookup function.
The equality identifies the global law of the memoized function with that
product construction, including agreement at repeated keys. -/
@[trust_claim] theorem mem_firstOrder {key τ : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (body : Syntax.Core.Code (key :: context) .prob τ) (bodySafe : Safe body Measure.Set.univ)
    (resultEvidence : Syntax.FirstOrder τ) :
    Meaning.meaning (Syntax.Core.Code.mem keyEvidence body)
        (Safe.mem_firstOrder keyEvidence bodySafe resultEvidence) =
      Space.Countable.memValue keyEvidence resultEvidence (Meaning.meaning body bodySafe) :=
  Hom.ext fun input =>
    (mem_apply keyEvidence body _ bodySafe
        (Space.Memo.MemoResult.firstOrder keyEvidence resultEvidence) input).trans
      (congrArg (fun value => Hom.toFun value input)
        (FirstOrder.MemoProduct.selectedMemValue_firstOrder keyEvidence _
          (Meaning.meaning body bodySafe) resultEvidence))

/-- A value case split everywhere selects the branch its scrutinee's tag
names, at the payload beside the environment. -/
@[trust_claim] theorem valueSumCases_apply {left right result : Syntax.Type.Ty}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.val result))
    (second : Syntax.Core.Phrase (right :: context) (.val result))
    (safe : Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) Measure.Set.univ)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.valueSumCases scrutinee first second) safe input =
      Space.Operations.sumCases (Meaning.meaning scrutinee scrutineeSafe)
        (Meaning.meaning first firstSafe) (Meaning.meaning second secondSafe) input :=
  Region.cases_sumCases (region := Measure.Set.univ) (Region.everywhere context input) rfl
    (fun inner => Meaning.meaningOn_eq_meaning first firstSafe _ inner)
    (fun inner => Meaning.meaningOn_eq_meaning second secondSafe _ inner)

/-- A `vmap` everywhere is the product, over the shape, of its body's global
meaning at each entry of its tensor beside the environment. -/
@[trust_claim] theorem vmap_apply {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument)))
    (body : Syntax.Core.Phrase (argument :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.vmap values body) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.vmap values body) safe input =
      Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result)
        (Space.Tensor.Laws.product grade shape
          (Space.Tensor.vmapFactor (Meaning.meaning values valuesSafe)
            (Meaning.meaning body bodySafe))
          input) := by
  obtain ⟨_, extended⟩ := safe
  exact congrArg (Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result)).toFun
    (Space.Tensor.Laws.product_congr_at grade shape _ _ fun _ =>
      Meaning.meaningOn_eq_meaning body bodySafe extended _)

/-- A tabulation is safe everywhere when its body is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.tabulate {shape : Syntax.Type.Shape}
    {ty : Syntax.Type.Ty} {body : Syntax.Core.Phrase (.index shape :: context) (.val ty)}
    (bodySafe : Safe body Measure.Set.univ) :
    Safe (Syntax.Core.Phrase.tabulate body) Measure.Set.univ :=
  safe_restrict (larger := Measure.Set.univ)
    (smaller := Region.extend Measure.Set.univ (.index shape)) body (fun _ _ => trivial) bodySafe

/-- A tabulation everywhere, read at an index, is its body's global meaning at
the index beside the environment. -/
@[trust_claim] theorem tabulate_apply {shape : Syntax.Type.Shape} {ty : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (.index shape :: context) (.val ty))
    (safe : Safe (Syntax.Core.Phrase.tabulate body) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (index : Syntax.Type.Shape.Index shape) :
    Meaning.meaning (Syntax.Core.Phrase.tabulate body) safe input index =
      Meaning.meaning body bodySafe (index, input) := by
  have extended : Safe body (Region.extend Measure.Set.univ (.index shape)) := safe
  exact Meaning.meaningOn_eq_meaning body bodySafe extended
    (Region.extendMap Measure.Set.univ (.index shape) (index, Region.everywhere context input))

/-- A variable everywhere is its lookup in the environment. -/
@[trust_claim] theorem var_apply {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty)
    (safe : Safe (Syntax.Core.Phrase.var boundVar) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.var boundVar) safe input =
      Space.Types.lookup boundVar input :=
  (rfl)

/-- A unary operation everywhere applies the operation's value to its
operand's meaning. -/
@[trust_claim] theorem unary_apply {argument result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp argument result)
    (operand : Syntax.Core.Phrase context (.val argument))
    (safe : Safe (Syntax.Core.Phrase.unary op operand) Measure.Set.univ)
    (operandSafe : Safe operand Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.unary op operand) safe input =
      Space.Operations.unaryValue op (Meaning.meaning operand operandSafe input) :=
  (rfl)

/-- A binary operation everywhere applies the operation's value to its
operands' meanings. -/
@[trust_claim] theorem binary_apply {left right result : Syntax.Type.Ty}
    (op : Syntax.Core.BinaryOp left right result)
    (leftOperand : Syntax.Core.Phrase context (.val left))
    (rightOperand : Syntax.Core.Phrase context (.val right))
    (safe : Safe (Syntax.Core.Phrase.binary op leftOperand rightOperand) Measure.Set.univ)
    (leftSafe : Safe leftOperand Measure.Set.univ) (rightSafe : Safe rightOperand Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.binary op leftOperand rightOperand) safe input =
      Space.Operations.binaryValue op
        (Meaning.meaning leftOperand leftSafe input,
          Meaning.meaning rightOperand rightSafe input) :=
  (rfl)

/-- A reduction everywhere reduces its tensor's meaning. -/
@[trust_claim] theorem reduce_apply {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    (op : Syntax.Core.Reduction) (numeric : Syntax.Core.Numeric element)
    (tensor : Syntax.Core.Phrase context (.val (.tensor shape element)))
    (safe : Safe (Syntax.Core.Phrase.reduce op numeric tensor) Measure.Set.univ)
    (tensorSafe : Safe tensor Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.reduce op numeric tensor) safe input =
      Space.Operations.reduce shape op numeric (Meaning.meaning tensor tensorSafe input) :=
  (rfl)

end RePPL.Ch.Meaning.Safe.Values
