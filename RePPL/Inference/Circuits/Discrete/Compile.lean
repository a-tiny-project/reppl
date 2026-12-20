module

public import RePPL.Inference.Circuits.Discrete.Builder
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Compile

open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open Carrier.Base (base)
open Builder

variable {depth : Nat}

/-! Compilation emits one circuit per fragment. The circuit's inputs are the
coordinates of the environment outside the fragment, then the fragment's own
draws and score leaves. One operation accepts for each bit pattern of the value
the fragment returns: it holds where every score leaf takes its path condition
and the fragment returns that pattern. A Boolean has two.

A finite value is its binary digits, most significant first. A draw scans each
row its table can read: lane by lane, a flip at the lane's share of what is
left, and the row's lane is the first whose flip holds. The lane drawn is the
row's that the table reads, chosen by the digits of the values it is read
at. -/

/-- References that read a list of constants. -/
def constants (falsity truth : Nat) (bits : List Bool) : List Nat :=
  bits.map fun bit => cond bit truth falsity

theorem constants_bounded {variables : Nat} {builder : Builder variables}
    (falsity truth : Fin builder.size) (bits : List Bool) :
    Bounded builder (constants falsity.val truth.val bits) := fun root member => by
  rcases List.mem_map.mp member with ⟨bit, _, rfl⟩
  cases bit
  · exact falsity.isLt
  · exact truth.isLt

theorem read_constants {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (falsity truth : Nat) (falseReads : builder.eval assignment falsity = false)
    (trueReads : builder.eval assignment truth = true) :
    (bits : List Bool) → read builder assignment (constants falsity truth bits) = bits
  | [] => rfl
  | bit :: rest => by
      have tail := read_constants builder assignment falsity truth falseReads trueReads rest
      cases bit
      · exact congr (congrArg List.cons falseReads) tail
      · exact congr (congrArg List.cons trueReads) tail

/-- Every list of references is of operations of the builder. -/
def BoundedAll {variables : Nat} (builder : Builder variables) (items : List (List Nat)) : Prop :=
  ∀ item, item ∈ items → Bounded builder item

theorem BoundedAll.extend {variables : Nat} {earlier later : Builder variables}
    {items : List (List Nat)} (bounded : BoundedAll earlier items)
    (extension : Builder.Extension earlier later) : BoundedAll later items :=
  fun item member => (bounded item member).extend extension

theorem BoundedAll.getD {variables : Nat} {builder : Builder variables} {items : List (List Nat)}
    (bounded : BoundedAll builder items) (position : Nat) :
    Bounded builder (items.getD position []) := by
  rw [List.getD_eq_getElem?_getD]
  cases found : items[position]? with
  | none => exact Bounded.nil builder
  | some item => exact bounded item (List.mem_of_getElem? found)

/-- Earlier lists of references read the same in a later builder. -/
theorem reads_extend {variables : Nat} {earlier later : Builder variables}
    (extension : Builder.Extension earlier later) (assignment : Nat → Bool)
    (items : List (List Nat)) (bounded : BoundedAll earlier items) :
    items.map (read later assignment) = items.map (read earlier assignment) :=
  List.map_congr_left fun item member => read_extend extension assignment item (bounded item member)

/-- Emitted references whose values are a list of Booleans. -/
@[trust_claim] structure Bundle {variables : Nat} (input : Builder variables) {context : Ctx}
    (bindings : Builder.Bindings input depth context)
    (meaning : Fragment.Valuation context → (Nat → Bool) → List Bool) where
  builder : Builder variables
  extension : Builder.Extension input builder
  roots : List Nat
  bounded : Bounded builder roots
  correct : ∀ assignment valuation, bindings.Agree assignment valuation →
    read builder assignment roots = meaning valuation assignment

/-- Emitted lists of references, each reading a list of Booleans. -/
@[trust_claim] structure Bundles {variables : Nat} (input : Builder variables) {context : Ctx}
    (bindings : Builder.Bindings input depth context)
    (meaning : Fragment.Valuation context → (Nat → Bool) → List (List Bool)) where
  builder : Builder variables
  extension : Builder.Extension input builder
  items : List (List Nat)
  bounded : BoundedAll builder items
  correct : ∀ assignment valuation, bindings.Agree assignment valuation →
    items.map (read builder assignment) = meaning valuation assignment

/-- Emit references to a list of constants. -/
def Bundle.constant {variables : Nat} {context : Ctx} (input : Builder variables)
    (bindings : Builder.Bindings input depth context) (bits : List Bool) :
    Bundle input bindings (fun _ _ => bits) :=
  let falsity := Builder.Emitted.constant input bindings false
  let truth := Builder.Emitted.constant falsity.builder (bindings.extend falsity.extension) true
  ⟨truth.builder, falsity.extension.trans truth.extension,
    constants (truth.extension.reference falsity.root).val truth.root.val bits,
    constants_bounded (truth.extension.reference falsity.root) truth.root bits,
    fun assignment _ _ => read_constants truth.builder assignment _ _
      ((truth.extension.eval_reference assignment falsity.root).trans
        (Builder.Emitted.constant_eval input bindings false assignment))
      (Builder.Emitted.constant_eval falsity.builder (bindings.extend falsity.extension) true
        assignment) bits⟩

/-- Compile finite syntax to the references of its digits. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Finite.compile
    {context : Ctx} {count : Nat} {value : context ⊢ Ty.index [count]}
    (expression : Fragment.Finite depth value) {variables : Nat} (builder : Builder variables)
    (bindings : Builder.Bindings builder depth context) :
    Bundle builder bindings (fun valuation _ =>
      Fragment.digits (Fragment.bitWidth count) (expression.eval valuation).1.val) :=
  match expression with
  | .var bound inside =>
      ⟨builder, .refl builder, bindings.index bound, bindings.indexBound bound,
        fun _ _ agree => agree.index bound inside⟩
  | .literal given =>
      Bundle.constant builder bindings (Fragment.digits (Fragment.bitWidth count) given.1.val)

set_option backward.proofsInPublic true in
/-- Emit whether two lists of references read the same Booleans. -/
@[trust_claim] def Bundle.same {variables : Nat} {context : Ctx} :
    (left right : List Nat) → (input : Builder variables) →
      (bindings : Builder.Bindings input depth context) → Bounded input left →
      Bounded input right →
      Builder.Emitted input bindings (fun _ assignment =>
        read input assignment left == read input assignment right)
  | [], [], input, bindings, _, _ =>
      (Builder.Emitted.constant input bindings true).congr (fun _ _ _ => rfl)
  | [], _ :: _, input, bindings, _, _ =>
      (Builder.Emitted.constant input bindings false).congr (fun _ _ _ => rfl)
  | _ :: _, [], input, bindings, _, _ =>
      (Builder.Emitted.constant input bindings false).congr (fun _ _ _ => rfl)
  | first :: left, second :: right, input, bindings, leftBounded, rightBounded =>
      let head := Builder.Emitted.beq input bindings ⟨first, leftBounded.head⟩
        ⟨second, rightBounded.head⟩
      let tail := Bundle.same left right head.builder (bindings.extend head.extension)
        (leftBounded.tail.extend head.extension) (rightBounded.tail.extend head.extension)
      let both := Builder.Emitted.and tail.builder
        ((bindings.extend head.extension).extend tail.extension)
        (tail.extension.reference head.root) tail.root
      (head.after (tail.after both)).congr (fun assignment valuation agree => by
        have headCorrect := head.correct assignment valuation agree
        have tailCorrect := tail.correct assignment valuation (agree.extend head.extension)
        rw [read_extend head.extension assignment _ leftBounded.tail,
          read_extend head.extension assignment _ rightBounded.tail] at tailCorrect
        simp only [Builder.Extension.eval_reference, headCorrect, tailCorrect]
        rfl)

/-- Two values of an index type are equal exactly when their digits are. -/
theorem digits_beq {count : Nat} (left right : Shape.Index [count]) :
    (Fragment.digits (Fragment.bitWidth count) left.1.val ==
        Fragment.digits (Fragment.bitWidth count) right.1.val) =
      Shape.indexEqual [count] left right := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Shape.indexEqual_iff]
  constructor
  · intro same
    have fits := Fragment.le_bitWidth count
    exact Prod.ext (Fin.ext (Fragment.digits_injective _ _ _
      (Nat.lt_of_lt_of_le left.1.isLt fits) (Nat.lt_of_lt_of_le right.1.isLt fits) same)) rfl
  · intro same
    rw [same]

set_option backward.proofsInPublic true in
/-- Compile Boolean syntax to one reference. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Boolean.compile {context : Ctx}
    {value : context ⊢ 𝔹} (expression : Fragment.Boolean depth value) {variables : Nat}
    (builder : Builder variables) (bindings : Builder.Bindings builder depth context) :
    Builder.Emitted builder bindings (fun valuation _ => expression.eval valuation) :=
  match expression with
  | .var bound =>
      ⟨builder, .refl builder, ⟨bindings.bool bound, bindings.boolBound bound⟩,
        fun _ _ agree => agree.bool bound⟩
  | .literal given => (Builder.Emitted.constant builder bindings given).congr (fun _ _ _ => rfl)
  | .ite condition left right =>
      let first := condition.compile builder bindings
      let second := left.compile first.builder (bindings.extend first.extension)
      let third :=
        right.compile second.builder ((bindings.extend first.extension).extend second.extension)
      let chosen := Builder.Emitted.ite third.builder
        (((bindings.extend first.extension).extend second.extension).extend third.extension)
        ((second.extension.trans third.extension).reference first.root)
        (third.extension.reference second.root) third.root
      (first.after (second.after (third.after chosen))).congr (fun assignment valuation agree => by
        have firstCorrect := first.correct assignment valuation agree
        have secondCorrect := second.correct assignment valuation (agree.extend first.extension)
        have thirdCorrect := third.correct assignment valuation
          ((agree.extend first.extension).extend second.extension)
        simp only [Builder.Extension.eval_reference, firstCorrect, secondCorrect, thirdCorrect]
        rfl)
  | .equal left right =>
      let first := left.compile builder bindings
      let second := right.compile first.builder (bindings.extend first.extension)
      let same := Bundle.same first.roots second.roots second.builder
        ((bindings.extend first.extension).extend second.extension)
        (first.bounded.extend second.extension) second.bounded
      ⟨same.builder, first.extension.trans (second.extension.trans same.extension), same.root,
        fun assignment valuation agree => by
          have firstCorrect := first.correct assignment valuation agree
          have secondCorrect := second.correct assignment valuation (agree.extend first.extension)
          have sameCorrect := same.correct assignment valuation
            ((agree.extend first.extension).extend second.extension)
          rw [read_extend second.extension assignment _ first.bounded, firstCorrect,
            secondCorrect] at sameCorrect
          exact sameCorrect.trans (digits_beq _ _)⟩

theorem weight_compile_leaf_correct {context : Ctx} {variables : Nat}
    {builder : Builder variables} {bindings : Builder.Bindings builder depth context}
    {active : Fin builder.size} {offset : Nat}
    (leaf : Builder.Emitted builder bindings (fun _ assignment => assignment offset))
    (assignment : Nat → Bool) (valuation : Fragment.Valuation context)
    (agree : bindings.Agree assignment valuation) :
    (leaf.builder.eval assignment leaf.root ==
        leaf.builder.eval assignment (leaf.extension.reference active)) =
      (assignment offset == builder.eval assignment active) := by
  simp only [Builder.Extension.eval_reference, leaf.correct assignment valuation agree]

theorem weight_compile_ite_correct {context : Ctx} {variables : Nat}
    {builder : Builder variables} {bindings : Builder.Bindings builder depth context}
    {active : Fin builder.size} {offset : Nat}
    {condVal : context ⊢ 𝔹} (condition : Fragment.Boolean depth condVal)
    {highVal lowVal : context ⊢ ℝ≥0}
    (high : Fragment.Weight depth highVal) (low : Fragment.Weight depth lowVal)
    (tested : Builder.Emitted builder bindings (fun valuation _ => condition.eval valuation))
    (falsity : Builder.Emitted tested.builder (bindings.extend tested.extension) (fun _ _ => false))
    (highActive : Builder.Emitted falsity.builder
      ((bindings.extend tested.extension).extend falsity.extension)
      (fun _ assignment =>
        cond (falsity.builder.eval assignment (falsity.extension.reference tested.root))
          (falsity.builder.eval assignment ((tested.extension.trans falsity.extension).reference active))
          (falsity.builder.eval assignment falsity.root)))
    (lowActive : Builder.Emitted highActive.builder
      (((bindings.extend tested.extension).extend falsity.extension).extend highActive.extension)
      (fun _ assignment =>
        cond (highActive.builder.eval assignment
            (highActive.extension.reference (falsity.extension.reference tested.root)))
          (highActive.builder.eval assignment (highActive.extension.reference falsity.root))
          (highActive.builder.eval assignment
            (highActive.extension.reference ((tested.extension.trans falsity.extension).reference active)))))
    (highGuard : Builder.Emitted lowActive.builder
      ((((bindings.extend tested.extension).extend falsity.extension).extend
          highActive.extension).extend lowActive.extension)
      (fun valuation assignment =>
        high.run offset valuation assignment
          (lowActive.builder.eval assignment (lowActive.extension.reference highActive.root))))
    (lowGuard : Builder.Emitted highGuard.builder
      (((((bindings.extend tested.extension).extend falsity.extension).extend
          highActive.extension).extend lowActive.extension).extend highGuard.extension)
      (fun valuation assignment =>
        low.run (offset + high.width) valuation assignment
          (highGuard.builder.eval assignment (highGuard.extension.reference lowActive.root))))
    (assignment : Nat → Bool) (valuation : Fragment.Valuation context)
    (agree : bindings.Agree assignment valuation) :
    (lowGuard.builder.eval assignment (lowGuard.extension.reference highGuard.root) &&
        lowGuard.builder.eval assignment lowGuard.root) =
      (Fragment.Weight.ite condition high low).run offset valuation assignment
        (builder.eval assignment active) := by
  have agreeTested := agree.extend tested.extension
  have agreeFalsity := agreeTested.extend falsity.extension
  have agreeHigh := agreeFalsity.extend highActive.extension
  have agreeLow := agreeHigh.extend lowActive.extension
  have testedCorrect := tested.correct assignment valuation agree
  have falsityCorrect := falsity.correct assignment valuation agreeTested
  have highActiveCorrect := highActive.correct assignment valuation agreeFalsity
  have lowActiveCorrect := lowActive.correct assignment valuation agreeHigh
  have highCorrect := highGuard.correct assignment valuation agreeLow
  have lowCorrect := lowGuard.correct assignment valuation (agreeLow.extend highGuard.extension)
  simp only [Builder.Extension.eval_reference] at highActiveCorrect lowActiveCorrect
  simp only [Builder.Extension.eval_reference, highCorrect, lowCorrect, highActiveCorrect,
    lowActiveCorrect, testedCorrect, falsityCorrect, Fragment.Weight.run]
  cases builder.eval assignment active <;> cases condition.eval valuation <;> rfl

set_option backward.proofsInPublic true in
/-- Compile a weight's leaf constraints to one reference. `active` refers to
the condition of the path that reached the weight. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Weight.compile {context : Ctx}
    {weight : context ⊢ ℝ≥0} (expression : Fragment.Weight depth weight) {variables : Nat}
    (builder : Builder variables) (bindings : Builder.Bindings builder depth context)
    (active : Fin builder.size) (offset : Nat)
    (fits : offset + expression.width ≤ variables) :
    Builder.Emitted builder bindings (fun valuation assignment =>
      expression.run offset valuation assignment (builder.eval assignment active)) :=
  match expression with
  | .literal _ | .parameter _ =>
      let below : offset < variables := by simp only [Fragment.Weight.width] at fits; omega
      let leaf := Builder.Emitted.coordinate builder bindings ⟨offset, below⟩
      let eq := Builder.Emitted.beq leaf.builder (bindings.extend leaf.extension) leaf.root
        (leaf.extension.reference active)
      ⟨eq.builder, leaf.extension.trans eq.extension, eq.root, fun assignment valuation agree =>
        (eq.correct assignment valuation (agree.extend leaf.extension)).trans
          (weight_compile_leaf_correct (active := active) leaf assignment valuation agree)⟩
  | .ite condition high low =>
      let tested := condition.compile builder bindings
      let falsity :=
        Builder.Emitted.constant tested.builder (bindings.extend tested.extension) false
      let toTested := tested.extension.trans falsity.extension
      let highActive := Builder.Emitted.ite falsity.builder
        ((bindings.extend tested.extension).extend falsity.extension)
        (falsity.extension.reference tested.root) (toTested.reference active) falsity.root
      let lowActive := Builder.Emitted.ite highActive.builder
        (((bindings.extend tested.extension).extend falsity.extension).extend highActive.extension)
        (highActive.extension.reference (falsity.extension.reference tested.root))
        (highActive.extension.reference falsity.root)
        (highActive.extension.reference (toTested.reference active))
      let highBindings :=
        (((bindings.extend tested.extension).extend falsity.extension).extend
            highActive.extension).extend
          lowActive.extension
      let highGuard :=
        high.compile lowActive.builder highBindings (lowActive.extension.reference highActive.root)
          offset (by simp only [Fragment.Weight.width] at fits; omega)
      let lowGuard :=
        low.compile highGuard.builder (highBindings.extend highGuard.extension)
          (highGuard.extension.reference lowActive.root) (offset + high.width)
          (by simp only [Fragment.Weight.width] at fits; omega)
      let both := Builder.Emitted.and lowGuard.builder
        ((highBindings.extend highGuard.extension).extend lowGuard.extension)
        (lowGuard.extension.reference highGuard.root) lowGuard.root
      ⟨both.builder,
        tested.extension.trans (falsity.extension.trans (highActive.extension.trans
          (lowActive.extension.trans (highGuard.extension.trans
            (lowGuard.extension.trans both.extension))))),
        both.root,
        fun assignment valuation agree =>
          (both.correct assignment valuation
              ((((((agree.extend tested.extension).extend falsity.extension).extend
                highActive.extension).extend lowActive.extension).extend
                highGuard.extension).extend lowGuard.extension)).trans
            (weight_compile_ite_correct condition high low tested falsity highActive lowActive
              highGuard lowGuard assignment valuation agree)⟩

set_option backward.proofsInPublic true in
/-- Compile a return to one reference per Boolean it holds. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Output.compile
    {context : Ctx} {ty : Ty} {value : context ⊢ ty} (output : Fragment.Output depth value)
    {variables : Nat} (builder : Builder variables) (bindings : Builder.Bindings builder depth context) :
    Bundle builder bindings (fun valuation _ => output.shape.bits (output.eval valuation)) :=
  match output with
  | .bool expression =>
      let emitted := expression.compile builder bindings
      ⟨emitted.builder, emitted.extension, [emitted.root.val],
        Bounded.cons emitted.root (Bounded.nil _), fun assignment valuation agree =>
          congrArg (fun value => [value]) (emitted.correct assignment valuation agree)⟩
  | .finite _ expression => expression.compile builder bindings
  | .unit => ⟨builder, .refl builder, [], Bounded.nil _, fun _ _ _ => rfl⟩
  | .pair first second =>
      let head := first.compile builder bindings
      let tail := second.compile head.builder (bindings.extend head.extension)
      ⟨tail.builder, head.extension.trans tail.extension, head.roots ++ tail.roots,
        (head.bounded.extend tail.extension).append tail.bounded,
        fun assignment valuation agree => by
          rw [read_append, read_extend tail.extension assignment _ head.bounded,
            head.correct assignment valuation agree,
            tail.correct assignment valuation (agree.extend head.extension)]
          rfl⟩

/-- Choosing between two lists of one length, entry by entry, chooses a list. -/
theorem zipWith_cond (condition : Bool) :
    (left right : List Bool) → left.length = right.length →
      List.zipWith (fun high low => cond condition high low) left right = cond condition left right
  | [], [], _ => by cases condition <;> rfl
  | high :: left, low :: right, same => by
      have rest := zipWith_cond condition left right (Nat.succ.inj same)
      rw [List.zipWith_cons_cons, rest]
      cases condition <;> rfl
  | [], _ :: _, same => nomatch same
  | _ :: _, [], same => nomatch same

/-- A builder extended by a list of emitted references, apart from what the
references mean. An emitter that recurses over this and states its meaning in a
theorem of its own reduces in the kernel without carrying the meaning through
every step. -/
structure Wires {variables : Nat} (input : Builder variables) where
  builder : Builder variables
  extension : Builder.Extension input builder
  roots : List Nat
  bounded : Bounded builder roots

/-- The conditionals `Bundle.mux` emits, one per pair of references. -/
def muxWires {variables : Nat} :
    (left right : List Nat) → (input : Builder variables) → (condition : Fin input.size) →
      Bounded input left → Bounded input right → Wires input
  | [], _, input, _, _, _ => ⟨input, .refl input, [], Bounded.nil _⟩
  | _ :: _, [], input, _, _, _ => ⟨input, .refl input, [], Bounded.nil _⟩
  | high :: left, low :: right, input, condition, leftBounded, rightBounded =>
      let pushed := input.push (.ite condition high low)
        ⟨condition.isLt, leftBounded.head, rightBounded.head⟩
      let extension := input.extension_push (.ite condition high low)
        ⟨condition.isLt, leftBounded.head, rightBounded.head⟩
      let tail := muxWires left right pushed (extension.reference condition)
        (leftBounded.tail.extend extension) (rightBounded.tail.extend extension)
      ⟨tail.builder, extension.trans tail.extension, input.size :: tail.roots,
        Bounded.cons (tail.extension.reference (input.last (.ite condition high low)
          ⟨condition.isLt, leftBounded.head, rightBounded.head⟩)) tail.bounded⟩

/-- The emitted conditionals read the choice between the two lists, entry by entry. -/
theorem muxWires_read {variables : Nat} (assignment : Nat → Bool) :
    (left right : List Nat) → (input : Builder variables) → (condition : Fin input.size) →
      (leftBounded : Bounded input left) → (rightBounded : Bounded input right) →
      read (muxWires left right input condition leftBounded rightBounded).builder assignment
          (muxWires left right input condition leftBounded rightBounded).roots =
        List.zipWith (fun high low => cond (input.eval assignment condition.val) high low)
          (read input assignment left) (read input assignment right)
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | high :: left, low :: right, input, condition, leftBounded, rightBounded => by
      have extension := input.extension_push (.ite condition high low)
        ⟨condition.isLt, leftBounded.head, rightBounded.head⟩
      have tailCorrect := muxWires_read assignment left right _ (extension.reference condition)
        (leftBounded.tail.extend extension) (rightBounded.tail.extend extension)
      rw [read_extend extension assignment _ leftBounded.tail,
        read_extend extension assignment _ rightBounded.tail,
        Builder.Extension.eval_reference] at tailCorrect
      have headCorrect := ((muxWires left right _ (extension.reference condition)
          (leftBounded.tail.extend extension) (rightBounded.tail.extend extension)).extension.eval
            assignment (input.last (.ite condition high low)
              ⟨condition.isLt, leftBounded.head, rightBounded.head⟩)).trans
        (input.push_ite condition ⟨high, leftBounded.head⟩ ⟨low, rightBounded.head⟩ assignment)
      exact congr (congrArg List.cons headCorrect) tailCorrect

set_option backward.proofsInPublic true in
/-- Emit one conditional per pair of references. -/
@[trust_claim] def Bundle.mux {variables : Nat} {context : Ctx} (left right : List Nat)
    (input : Builder variables) (bindings : Builder.Bindings input depth context)
    (condition : Fin input.size) (leftBounded : Bounded input left)
    (rightBounded : Bounded input right) :
    Bundle input bindings (fun _ assignment =>
      List.zipWith (fun high low => cond (input.eval assignment condition.val) high low)
        (read input assignment left) (read input assignment right)) :=
  ⟨(muxWires left right input condition leftBounded rightBounded).builder,
    (muxWires left right input condition leftBounded rightBounded).extension,
    (muxWires left right input condition leftBounded rightBounded).roots,
    (muxWires left right input condition leftBounded rightBounded).bounded,
    fun assignment _ _ =>
      muxWires_read assignment left right input condition leftBounded rightBounded⟩

/-- The inputs and conditionals `Bundle.scan` emits. -/
def scanWires {variables : Nat} (width count : Nat) :
    (sticks : List Run.Stick) → (input : Builder variables) → (falsity truth : Fin input.size) →
      (offset : Nat) → offset + Run.Stick.width sticks ≤ variables → (current : Nat) →
      Wires input
  | [], input, falsity, truth, _, _, current =>
      ⟨input, .refl input,
        constants falsity.val truth.val (Fragment.digits width (current % count)),
        constants_bounded falsity truth _⟩
  | .fixed true :: _, input, falsity, truth, _, _, current =>
      ⟨input, .refl input,
        constants falsity.val truth.val (Fragment.digits width (current % count)),
        constants_bounded falsity truth _⟩
  | .fixed false :: rest, input, falsity, truth, offset, fits, current =>
      scanWires width count rest input falsity truth offset fits (current + 1)
  | .drawn _ :: rest, input, falsity, truth, offset, fits, current =>
      have below : offset < variables := by simp only [Run.Stick.width] at fits; omega
      let extension := input.extension_push (.variable offset) below
      let later := scanWires width count rest (input.push (.variable offset) below)
        (extension.reference falsity) (extension.reference truth) (offset + 1)
        (by simp only [Run.Stick.width] at fits; omega) (current + 1)
      let toLater := extension.trans later.extension
      let both := muxWires
        (constants falsity.val truth.val (Fragment.digits width (current % count))) later.roots
        later.builder (later.extension.reference (input.last (.variable offset) below))
        (constants_bounded (toLater.reference falsity) (toLater.reference truth) _) later.bounded
      ⟨both.builder, extension.trans (later.extension.trans both.extension), both.roots,
        both.bounded⟩

/-- The emitted references read the digits of the lane the scan draws. -/
theorem scanWires_read {variables : Nat} (width count : Nat) (assignment : Nat → Bool) :
    (sticks : List Run.Stick) → (input : Builder variables) → (falsity truth : Fin input.size) →
      input.eval assignment falsity = false → input.eval assignment truth = true →
      (offset : Nat) → (fits : offset + Run.Stick.width sticks ≤ variables) → (current : Nat) →
      read (scanWires width count sticks input falsity truth offset fits current).builder assignment
          (scanWires width count sticks input falsity truth offset fits current).roots =
        Fragment.digits width (Run.Stick.lane sticks offset assignment current % count)
  | [], input, _, _, falseReads, trueReads, _, _, _ =>
      read_constants input assignment _ _ falseReads trueReads _
  | .fixed true :: _, input, _, _, falseReads, trueReads, _, _, _ =>
      read_constants input assignment _ _ falseReads trueReads _
  | .fixed false :: rest, input, falsity, truth, falseReads, trueReads, offset, fits, current =>
      scanWires_read width count assignment rest input falsity truth falseReads trueReads offset
        fits (current + 1)
  | .drawn _ :: rest, input, falsity, truth, falseReads, trueReads, offset, fits, current => by
      have below : offset < variables := by simp only [Run.Stick.width] at fits; omega
      let extension := input.extension_push (.variable offset) below
      let later := scanWires width count rest (input.push (.variable offset) below)
        (extension.reference falsity) (extension.reference truth) (offset + 1)
        (by simp only [Run.Stick.width] at fits; omega) (current + 1)
      let toLater := extension.trans later.extension
      have laterCorrect : read later.builder assignment later.roots = _ :=
        scanWires_read width count assignment rest (input.push (.variable offset) below)
          (extension.reference falsity) (extension.reference truth)
          ((extension.eval_reference assignment falsity).trans falseReads)
          ((extension.eval_reference assignment truth).trans trueReads) (offset + 1) _ (current + 1)
      have bothCorrect := muxWires_read assignment
        (constants falsity.val truth.val (Fragment.digits width (current % count))) later.roots
        later.builder (later.extension.reference (input.last (.variable offset) below))
        (constants_bounded (toLater.reference falsity) (toLater.reference truth) _) later.bounded
      rw [Builder.Extension.eval_reference,
        show (input.push (.variable offset) below).eval assignment
            (input.last (.variable offset) below) = assignment offset from
          input.push_variable ⟨offset, below⟩ assignment,
        laterCorrect,
        read_constants later.builder assignment falsity.val truth.val
          ((toLater.eval_reference assignment falsity).trans falseReads)
          ((toLater.eval_reference assignment truth).trans trueReads),
        zipWith_cond _ _ _ ((Fragment.digits_length _ _).trans
          (Fragment.digits_length _ _).symm)] at bothCorrect
      refine bothCorrect.trans ?_
      simp only [Run.Stick.lane]
      cases assignment offset <;> rfl

set_option backward.proofsInPublic true in
/-- Emit the digits of the lane a row's scan draws, counting from `current`.
`falsity` and `truth` refer to the two constants. -/
@[trust_claim] def Bundle.scan {variables : Nat} {context : Ctx} (width count : Nat)
    (sticks : List Run.Stick) (input : Builder variables)
    (bindings : Builder.Bindings input depth context) (falsity truth : Fin input.size)
    (falseReads : ∀ assignment, input.eval assignment falsity = false)
    (trueReads : ∀ assignment, input.eval assignment truth = true)
    (offset : Nat) (fits : offset + Run.Stick.width sticks ≤ variables) (current : Nat) :
    Bundle input bindings (fun _ assignment =>
      Fragment.digits width (Run.Stick.lane sticks offset assignment current % count)) :=
  ⟨(scanWires width count sticks input falsity truth offset fits current).builder,
    (scanWires width count sticks input falsity truth offset fits current).extension,
    (scanWires width count sticks input falsity truth offset fits current).roots,
    (scanWires width count sticks input falsity truth offset fits current).bounded,
    fun assignment _ _ =>
      scanWires_read width count assignment sticks input falsity truth (falseReads assignment)
        (trueReads assignment) offset fits current⟩

/-- The digits of the lane each row's scan draws, one row after another. -/
def rowBits (width count : Nat) : List (List Run.Stick) → Nat → (Nat → Bool) → List (List Bool)
  | [], _, _ => []
  | row :: rest, offset, assignment =>
      Fragment.digits width (Run.Stick.lane row offset assignment 0 % count) ::
        rowBits width count rest (offset + Run.Stick.width row) assignment

theorem rowBits_length (width count : Nat) :
    (rows : List (List Run.Stick)) → (offset : Nat) → (assignment : Nat → Bool) →
      (rowBits width count rows offset assignment).length = rows.length
  | [], _, _ => rfl
  | _ :: rest, _, assignment =>
      congrArg (· + 1) (rowBits_length width count rest _ assignment)

theorem rowBits_width (width count : Nat) :
    (rows : List (List Run.Stick)) → (offset : Nat) → (assignment : Nat → Bool) →
      ∀ item, item ∈ rowBits width count rows offset assignment → item.length = width
  | [], _, _, _, member => nomatch member
  | row :: rest, offset, assignment, item, member => by
      rcases List.mem_cons.mp member with same | later
      · rw [same]
        exact Fragment.digits_length _ _
      · exact rowBits_width width count rest _ assignment item later

/-- The row at a position reads the digits of the lane that row draws. -/
theorem rowBits_getD (width count : Nat) :
    (rows : List (List Run.Stick)) → (offset : Nat) → (assignment : Nat → Bool) →
      (position : Nat) → position < rows.length →
      (rowBits width count rows offset assignment).getD position [] =
        Fragment.digits width (Run.Rows.lane rows offset assignment position % count)
  | [], _, _, _, inside => nomatch inside
  | _ :: _, _, _, 0, _ => rfl
  | row :: rest, offset, assignment, position + 1, inside =>
      rowBits_getD width count rest (offset + Run.Stick.width row) assignment position
        (Nat.lt_of_succ_lt_succ inside)

set_option backward.proofsInPublic true in
/-- Emit every row's scan. -/
@[trust_claim] def Bundles.rows {variables : Nat} {context : Ctx} (width count : Nat) :
    (rows : List (List Run.Stick)) → (input : Builder variables) →
      (bindings : Builder.Bindings input depth context) → (falsity truth : Fin input.size) →
      (∀ assignment, input.eval assignment falsity = false) →
      (∀ assignment, input.eval assignment truth = true) →
      (offset : Nat) → offset + Run.Rows.width rows ≤ variables →
      Bundles input bindings (fun _ assignment => rowBits width count rows offset assignment)
  | [], input, _, _, _, _, _, _, _ =>
      ⟨input, .refl input, [], (fun _ member => nomatch member), fun _ _ _ => rfl⟩
  | row :: rest, input, bindings, falsity, truth, falseReads, trueReads, offset, fits =>
      let head := Bundle.scan width count row input bindings falsity truth falseReads trueReads offset
        (by simp only [Run.Rows.width] at fits; omega) 0
      let tail := Bundles.rows width count rest head.builder (bindings.extend head.extension)
        (head.extension.reference falsity) (head.extension.reference truth)
        (fun assignment => (head.extension.eval_reference assignment falsity).trans
          (falseReads assignment))
        (fun assignment => (head.extension.eval_reference assignment truth).trans
          (trueReads assignment))
        (offset + Run.Stick.width row) (by simp only [Run.Rows.width] at fits; omega)
      ⟨tail.builder, head.extension.trans tail.extension, head.roots :: tail.items,
        fun item member => by
          rcases List.mem_cons.mp member with same | later
          · rw [same]
            exact head.bounded.extend tail.extension
          · exact tail.bounded item later,
        fun assignment valuation agree => by
          have headCorrect := head.correct assignment valuation agree
          have tailCorrect := tail.correct assignment valuation (agree.extend head.extension)
          rw [List.map_cons, read_extend tail.extension assignment _ head.bounded, headCorrect,
            tailCorrect]
          rfl⟩

/-- The item at the value a list of digits reads, most significant first. A
digit splits the items at its weight, and is not read where no item lies past
it. -/
def choose : List Bool → List (List Bool) → List Bool
  | [], items => items.headD []
  | bit :: rest, items =>
      if items.length ≤ 2 ^ rest.length then choose rest items
      else
        List.zipWith (fun high low => cond bit high low)
          (choose rest (items.drop (2 ^ rest.length))) (choose rest (items.take (2 ^ rest.length)))

theorem choose_length (width : Nat) :
    (bits : List Bool) → (items : List (List Bool)) → items ≠ [] →
      (∀ item, item ∈ items → item.length = width) → (choose bits items).length = width
  | [], [], nonempty, _ => absurd rfl nonempty
  | [], item :: _, _, all => all item List.mem_cons_self
  | bit :: rest, items, nonempty, all => by
      rw [choose]
      split
      · exact choose_length width rest items nonempty all
      · rename_i large
        have positive := Nat.two_pow_pos rest.length
        rw [List.length_zipWith,
          choose_length width rest (items.drop (2 ^ rest.length))
            (fun empty => by
              have none := congrArg List.length empty
              rw [List.length_drop, List.length_nil] at none
              omega)
            (fun item member => all item (List.mem_of_mem_drop member)),
          choose_length width rest (items.take (2 ^ rest.length))
            (fun empty => by
              have none := congrArg List.length empty
              rw [List.length_take, List.length_nil] at none
              omega)
            (fun item member => all item (List.mem_of_mem_take member))]
        exact Nat.min_self width

/-- The digits of a position choose the item at it. -/
theorem choose_digits (width : Nat) :
    (size value : Nat) → (items : List (List Bool)) →
      (∀ item, item ∈ items → item.length = width) → value < items.length →
      items.length ≤ 2 ^ size → choose (Fragment.digits size value) items = items.getD value []
  | 0, value, items, _, inside, fits => by
      rw [Nat.pow_zero] at fits
      have zero : value = 0 := by omega
      subst zero
      cases items with
      | nil => exact nomatch inside
      | cons item rest => rfl
  | size + 1, value, items, all, inside, fits => by
      have positive := Nat.two_pow_pos size
      rw [Nat.pow_succ] at fits
      rw [Fragment.digits, choose, Fragment.digits_length]
      split
      · rename_i small
        rw [Nat.mod_eq_of_lt (by omega)]
        exact choose_digits width size value items all inside small
      · rename_i large
        rw [zipWith_cond _ _ _
          ((choose_length width _ _
            (fun empty => by
              have none := congrArg List.length empty
              rw [List.length_drop, List.length_nil] at none
              omega)
            (fun item member => all item (List.mem_of_mem_drop member))).trans
          (choose_length width _ _
            (fun empty => by
              have none := congrArg List.length empty
              rw [List.length_take, List.length_nil] at none
              omega)
            (fun item member => all item (List.mem_of_mem_take member))).symm)]
        by_cases above : 2 ^ size ≤ value
        · rw [decide_eq_true above, Bool.cond_true, Nat.mod_eq_sub_mod above,
            Nat.mod_eq_of_lt (by omega),
            choose_digits width size (value - 2 ^ size) (items.drop (2 ^ size))
              (fun item member => all item (List.mem_of_mem_drop member))
              (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega),
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            show 2 ^ size + (value - 2 ^ size) = value by omega]
        · rw [decide_eq_false above, Bool.cond_false, Nat.mod_eq_of_lt (by omega),
            choose_digits width size value (items.take (2 ^ size))
              (fun item member => all item (List.mem_of_mem_take member))
              (by rw [List.length_take]; omega) (by rw [List.length_take]; omega),
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (by omega)]

/-- The conditionals `Bundle.choose` emits. -/
def chooseWires {variables : Nat} :
    (bits : List Nat) → (items : List (List Nat)) → (input : Builder variables) →
      Bounded input bits → BoundedAll input items → Wires input
  | [], [], input, _, _ => ⟨input, .refl input, [], Bounded.nil _⟩
  | [], item :: _, input, _, itemsBounded =>
      ⟨input, .refl input, item, itemsBounded item List.mem_cons_self⟩
  | bit :: rest, items, input, bitsBounded, itemsBounded =>
      if items.length ≤ 2 ^ rest.length then
        chooseWires rest items input bitsBounded.tail itemsBounded
      else
        let low := chooseWires rest (items.take (2 ^ rest.length)) input bitsBounded.tail
          (fun item member => itemsBounded item (List.mem_of_mem_take member))
        let high := chooseWires rest (items.drop (2 ^ rest.length)) low.builder
          (bitsBounded.tail.extend low.extension)
          (fun item member =>
            (itemsBounded item (List.mem_of_mem_drop member)).extend low.extension)
        let both := muxWires high.roots low.roots high.builder
          ((low.extension.trans high.extension).reference ⟨bit, bitsBounded.head⟩) high.bounded
          (low.bounded.extend high.extension)
        ⟨both.builder, low.extension.trans (high.extension.trans both.extension), both.roots,
          both.bounded⟩

/-- The emitted conditionals read the item the digits choose. -/
theorem chooseWires_read {variables : Nat} (assignment : Nat → Bool) :
    (bits : List Nat) → (items : List (List Nat)) → (input : Builder variables) →
      (bitsBounded : Bounded input bits) → (itemsBounded : BoundedAll input items) →
      read (chooseWires bits items input bitsBounded itemsBounded).builder assignment
          (chooseWires bits items input bitsBounded itemsBounded).roots =
        choose (read input assignment bits) (items.map (read input assignment))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, _ => rfl
  | bit :: rest, items, input, bitsBounded, itemsBounded => by
      by_cases small : items.length ≤ 2 ^ rest.length
      · rw [chooseWires]
        simp only [small, ↓reduceIte]
        rw [chooseWires_read assignment rest items input bitsBounded.tail itemsBounded]
        change _ = Compile.choose (_ :: Builder.read input assignment rest) _
        simp only [Compile.choose, Builder.read_length, List.length_map, small, ↓reduceIte]
      · let low := chooseWires rest (items.take (2 ^ rest.length)) input bitsBounded.tail
          (fun item member => itemsBounded item (List.mem_of_mem_take member))
        let high := chooseWires rest (items.drop (2 ^ rest.length)) low.builder
          (bitsBounded.tail.extend low.extension)
          (fun item member =>
            (itemsBounded item (List.mem_of_mem_drop member)).extend low.extension)
        have lowCorrect : read low.builder assignment low.roots = _ :=
          chooseWires_read assignment rest _ input _ _
        have highCorrect : read high.builder assignment high.roots = _ :=
          chooseWires_read assignment rest _ low.builder _ _
        have bothCorrect := muxWires_read assignment high.roots low.roots high.builder
          ((low.extension.trans high.extension).reference ⟨bit, bitsBounded.head⟩) high.bounded
          (low.bounded.extend high.extension)
        rw [read_extend low.extension assignment _ bitsBounded.tail,
          reads_extend low.extension assignment _
            (fun item member => itemsBounded item (List.mem_of_mem_drop member))]
          at highCorrect
        rw [highCorrect, read_extend high.extension assignment _ low.bounded, lowCorrect,
          Builder.Extension.eval_reference] at bothCorrect
        rw [chooseWires]
        simp only [small, ↓reduceIte]
        refine bothCorrect.trans ?_
        change _ = Compile.choose (_ :: Builder.read input assignment rest) _
        simp only [Compile.choose, Builder.read_length, List.length_map, small, ↓reduceIte,
          List.map_drop, List.map_take]

set_option backward.proofsInPublic true in
/-- Emit the item the references of a list of digits choose. -/
@[trust_claim] def Bundle.choose {variables : Nat} {context : Ctx} (bits : List Nat)
    (items : List (List Nat)) (input : Builder variables)
    (bindings : Builder.Bindings input depth context) (bitsBounded : Bounded input bits)
    (itemsBounded : BoundedAll input items) :
    Bundle input bindings (fun _ assignment =>
      choose (read input assignment bits) (items.map (read input assignment))) :=
  ⟨(chooseWires bits items input bitsBounded itemsBounded).builder,
    (chooseWires bits items input bitsBounded itemsBounded).extension,
    (chooseWires bits items input bitsBounded itemsBounded).roots,
    (chooseWires bits items input bitsBounded itemsBounded).bounded,
    fun assignment _ _ => chooseWires_read assignment bits items input bitsBounded itemsBounded⟩

/-- A table's items grouped by the values the table is last read at: the group
at a position holds the items the last axis ranges over. Each group is read off
the front of the items the earlier groups left, so the grouping walks the items
once. -/
def slices {item : Type} : Nat → Nat → List (List item) → List (List (List item))
  | 0, _, _ => []
  | count + 1, extent, items =>
      ((List.range extent).map fun coordinate => items.getD coordinate []) ::
        slices count extent (items.drop extent)

/-- The group at a position holds the items at that position's coordinates. -/
theorem slices_eq {item : Type} (count extent : Nat) (items : List (List item)) :
    slices count extent items =
      (List.range count).map fun group =>
        (List.range extent).map fun coordinate => items.getD (group * extent + coordinate) [] := by
  induction count generalizing items with
  | zero => rfl
  | succ count ih =>
      rw [slices, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congr (congrArg List.cons ?_) (List.map_congr_left fun group _ => ?_)
      · exact List.map_congr_left fun coordinate _ => by rw [Nat.zero_mul, Nat.zero_add]
      · refine List.map_congr_left fun coordinate _ => ?_
        change (items.drop extent).getD (group * extent + coordinate) [] =
          items.getD ((group + 1) * extent + coordinate) []
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
          Nat.succ_mul, Nat.add_comm (group * extent) extent, Nat.add_assoc]

theorem getD_map {first second : Type} (function : List first → List second)
    (empty : function [] = []) (items : List (List first)) (position : Nat) :
    (items.map function).getD position [] = function (items.getD position []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases items[position]? with
  | none => exact empty.symm
  | some _ => rfl

theorem slices_map {first second : Type} (function : List first → List second)
    (empty : function [] = []) (count extent : Nat) (items : List (List first)) :
    slices count extent (items.map function) =
      (slices count extent items).map (List.map function) := by
  rw [slices_eq, slices_eq, List.map_map]
  refine List.map_congr_left fun group _ => ?_
  change _ = List.map function (List.map _ _)
  rw [List.map_map]
  exact List.map_congr_left fun coordinate _ => getD_map function empty items _

theorem getD_map_range {result : Type} (function : Nat → result) (size position : Nat)
    (fallback : result) (inside : position < size) :
    ((List.range size).map function).getD position fallback = function position := by
  simp [List.getD_eq_getElem?_getD, inside]

set_option backward.proofsInPublic true in
/-- Emit, for every slice, the item the digits choose. -/
@[trust_claim] def Bundles.each {variables : Nat} {context : Ctx} :
    (bits : List Nat) → (groups : List (List (List Nat))) → (input : Builder variables) →
      (bindings : Builder.Bindings input depth context) → Bounded input bits →
      (∀ group, group ∈ groups → BoundedAll input group) →
      Bundles input bindings (fun _ assignment =>
        groups.map fun group =>
          choose (read input assignment bits) (group.map (read input assignment)))
  | _, [], input, _, _, _ =>
      ⟨input, .refl input, [], (fun _ member => nomatch member), fun _ _ _ => rfl⟩
  | bits, group :: rest, input, bindings, bitsBounded, groupsBounded =>
      let head := Bundle.choose bits group input bindings bitsBounded
        (groupsBounded group List.mem_cons_self)
      let tail := Bundles.each bits rest head.builder (bindings.extend head.extension)
        (bitsBounded.extend head.extension)
        (fun other member =>
          (groupsBounded other (List.mem_cons_of_mem _ member)).extend head.extension)
      ⟨tail.builder, head.extension.trans tail.extension, head.roots :: tail.items,
        fun item member => by
          rcases List.mem_cons.mp member with same | later
          · rw [same]
            exact head.bounded.extend tail.extension
          · exact tail.bounded item later,
        fun assignment valuation agree => by
          have headCorrect := head.correct assignment valuation agree
          have tailCorrect := tail.correct assignment valuation (agree.extend head.extension)
          rw [List.map_cons, read_extend tail.extension assignment _ head.bounded, headCorrect,
            tailCorrect, read_extend head.extension assignment _ bitsBounded, List.map_cons]
          refine congrArg (List.cons _) (List.map_congr_left fun other member => ?_)
          rw [reads_extend head.extension assignment other
            (groupsBounded other (List.mem_cons_of_mem _ member))]⟩

/-- The item a table reads among one per literal it can read: every axis in
turn chooses by the digits of the value the table is read at. -/
def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.chosen {context : Ctx}
    {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty} {value : context ⊢ ty} :
    Fragment.Table depth form value → Fragment.Valuation context → List (List Bool) → List Bool
  | .literal _ _, _, items => items.headD []
  | .lookup (extent := extent) table index, valuation, items =>
      table.chosen valuation ((slices table.count extent items).map fun group =>
        choose (Fragment.digits (Fragment.bitWidth extent) (index.eval valuation).1.val) group)

/-- The item a table chooses is the one at the position of the literal it
reads. -/
theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.chosen_eq {context : Ctx}
    {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty} {value : context ⊢ ty}
    (width : Nat) (table : Fragment.Table depth form value)
    (valuation : Fragment.Valuation context) (items : List (List Bool))
    (all : ∀ item, item ∈ items → item.length = width) (length : items.length = table.count) :
    table.chosen valuation items = items.getD (table.position valuation) [] := by
  induction table generalizing items with
  | literal _ _ =>
      cases items with
      | nil => exact nomatch length
      | cons item rest => rfl
  | @lookup extent _ _ _ _ _ table index inner =>
      have lane := (index.eval valuation).1.isLt
      have inside := table.position_lt valuation
      have grown := Nat.mul_le_mul_right extent (Nat.succ_le_of_lt inside)
      rw [Nat.succ_mul] at grown
      simp only [Fragment.Table.count] at length
      have member : ∀ group coordinate, group < table.count → coordinate < extent →
          (items.getD (group * extent + coordinate) []).length = width := by
        intro group coordinate groupInside coordinateInside
        have wide := Nat.mul_le_mul_right extent (Nat.succ_le_of_lt groupInside)
        rw [Nat.succ_mul] at wide
        have found : group * extent + coordinate < items.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem found]
        exact all _ (List.getElem_mem found)
      simp only [Fragment.Table.chosen, Fragment.Table.position]
      rw [inner _
        (fun item found => by
          rcases List.mem_map.mp found with ⟨group, inGroups, rfl⟩
          rw [slices_eq] at inGroups
          rcases List.mem_map.mp inGroups with ⟨position, inRange, rfl⟩
          have positionInside := List.mem_range.mp inRange
          refine choose_length width _ _ ?_ ?_
          · intro empty
            have none := congrArg List.length empty
            rw [List.length_map, List.length_range, List.length_nil] at none
            omega
          · intro entry inEntry
            rcases List.mem_map.mp inEntry with ⟨coordinate, inCoordinates, rfl⟩
            exact member position coordinate positionInside (List.mem_range.mp inCoordinates))
        (by simp [slices_eq]),
        slices_eq, List.map_map, getD_map_range _ _ _ _ inside]
      change choose _ ((List.range extent).map _) = _
      rw [choose_digits width _ _ _
        (fun entry inEntry => by
          rcases List.mem_map.mp inEntry with ⟨coordinate, inCoordinates, rfl⟩
          exact member _ coordinate inside (List.mem_range.mp inCoordinates))
        (by rw [List.length_map, List.length_range]; exact lane)
        (by rw [List.length_map, List.length_range]; exact Fragment.le_bitWidth extent),
        getD_map_range _ _ _ _ lane]

set_option backward.proofsInPublic true in
/-- Emit the item a table reads among one per literal it can read. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.select
    {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : context ⊢ ty} :
    (table : Fragment.Table depth form value) → {variables : Nat} → (items : List (List Nat)) →
      (input : Builder variables) → (bindings : Builder.Bindings input depth context) →
      BoundedAll input items →
      Bundle input bindings (fun valuation assignment =>
        table.chosen valuation (items.map (read input assignment)))
  | .literal _ _, _, [], input, _, _ =>
      ⟨input, .refl input, [], Bounded.nil _, fun _ _ _ => rfl⟩
  | .literal _ _, _, item :: _, input, _, bounded =>
      ⟨input, .refl input, item, bounded item List.mem_cons_self, fun _ _ _ => rfl⟩
  | .lookup (extent := extent) table index, _, items, input, bindings, bounded =>
      let bits := index.compile input bindings
      let groups := Bundles.each bits.roots (slices table.count extent items) bits.builder
        (bindings.extend bits.extension) bits.bounded
        (fun group inGroups entry inEntry => by
          rw [slices_eq] at inGroups
          rcases List.mem_map.mp inGroups with ⟨position, _, rfl⟩
          rcases List.mem_map.mp inEntry with ⟨coordinate, _, rfl⟩
          exact (BoundedAll.getD bounded _).extend bits.extension)
      let inner := table.select groups.items groups.builder
        ((bindings.extend bits.extension).extend groups.extension) groups.bounded
      ⟨inner.builder, bits.extension.trans (groups.extension.trans inner.extension), inner.roots,
        inner.bounded, fun assignment valuation agree => by
          have bitsCorrect := bits.correct assignment valuation agree
          have groupsCorrect := groups.correct assignment valuation (agree.extend bits.extension)
          have innerCorrect := inner.correct assignment valuation
            ((agree.extend bits.extension).extend groups.extension)
          rw [groupsCorrect, bitsCorrect] at innerCorrect
          rw [innerCorrect, ← reads_extend bits.extension assignment items bounded]
          change _ = table.chosen valuation
            ((slices table.count extent (items.map (read bits.builder assignment))).map _)
          rw [slices_map _ rfl, List.map_map]
          rfl⟩

/-- Every bit pattern of a width, with true before false at each Boolean. -/
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | width + 1 =>
      (patterns width).map (fun rest => true :: rest) ++
        (patterns width).map (fun rest => false :: rest)

@[trust_claim] theorem mem_patterns : (pattern : List Bool) → pattern ∈ patterns pattern.length
  | [] => List.mem_singleton_self _
  | value :: rest => by
      have inner := mem_patterns rest
      refine List.mem_append.mpr ?_
      cases value
      · exact Or.inr (List.mem_map.mpr ⟨rest, inner, rfl⟩)
      · exact Or.inl (List.mem_map.mpr ⟨rest, inner, rfl⟩)

/-- What each pattern's reference reads: `active`, and the Booleans read that
pattern. -/
def matched (active : Bool) (bits : List Bool) (width : Nat) : List Bool :=
  (patterns width).map fun pattern => active && (bits == pattern)

theorem matched_nil (active : Bool) : matched active [] 0 = [active] := by
  cases active <;> rfl

theorem matched_cons (active bit : Bool) (rest : List Bool) (width : Nat) :
    matched active (bit :: rest) (width + 1) =
      matched (active && bit) rest width ++ matched (active && !bit) rest width := by
  simp only [matched, patterns, List.map_append, List.map_map, Function.comp_def]
  cases active <;> cases bit <;> simp [List.cons_beq_cons]

theorem bundle_split_cons_correct {variables : Nat} {context : Ctx}
    (bit : Nat) (rest : List Nat) (input : Builder variables)
    (bindings : Builder.Bindings input depth context) (active : Fin input.size)
    (bounded : Bounded input (bit :: rest))
    (yes : Builder.Emitted input bindings
      (fun _ assignment => input.eval assignment active && input.eval assignment bit))
    (negated : Builder.Emitted yes.builder (bindings.extend yes.extension)
      (fun _ assignment => !(yes.builder.eval assignment (yes.extension.reference ⟨bit, bounded.head⟩))))
    (no : Builder.Emitted negated.builder ((bindings.extend yes.extension).extend negated.extension)
      (fun _ assignment =>
        negated.builder.eval assignment ((yes.extension.trans negated.extension).reference active) &&
          negated.builder.eval assignment negated.root))
    (high : Bundle no.builder (bindings.extend (yes.extension.trans (negated.extension.trans no.extension)))
      (fun _ assignment =>
        matched (no.builder.eval assignment (no.extension.reference (negated.extension.reference yes.root)))
          (read no.builder assignment rest) rest.length))
    (low : Bundle high.builder
      ((bindings.extend (yes.extension.trans (negated.extension.trans no.extension))).extend high.extension)
      (fun _ assignment =>
        matched (high.builder.eval assignment (high.extension.reference no.root))
          (read high.builder assignment rest) rest.length))
    (assignment : Nat → Bool) (valuation : Fragment.Valuation context)
    (agree : bindings.Agree assignment valuation) :
    read low.builder assignment (high.roots ++ low.roots) =
      matched (input.eval assignment active.val) (read input assignment (bit :: rest)) (bit :: rest).length := by
  let toNo := yes.extension.trans (negated.extension.trans no.extension)
  have yesCorrect := yes.correct assignment valuation agree
  have agreeYes := agree.extend yes.extension
  have negatedCorrect := negated.correct assignment valuation agreeYes
  have noCorrect := no.correct assignment valuation (agreeYes.extend negated.extension)
  have agreeNo : (bindings.extend toNo).Agree assignment valuation := agree.extend toNo
  have highCorrect := high.correct assignment valuation agreeNo
  have lowCorrect := low.correct assignment valuation (agreeNo.extend high.extension)
  rw [Builder.Extension.eval_reference] at negatedCorrect
  rw [Builder.Extension.eval_reference, negatedCorrect] at noCorrect
  rw [read_extend toNo assignment _ bounded.tail, Builder.Extension.eval_reference,
    Builder.Extension.eval_reference, yesCorrect] at highCorrect
  rw [read_extend (toNo.trans high.extension) assignment _ bounded.tail,
    Builder.Extension.eval_reference, noCorrect] at lowCorrect
  rw [read_append, read_extend low.extension assignment _ high.bounded, highCorrect, lowCorrect]
  exact (matched_cons _ _ _ _).symm

set_option backward.proofsInPublic true in
/-- Emit, for every bit pattern, whether `active` holds and the references
read that pattern. The patterns share their prefixes: each Boolean splits the
condition reached so far into its true half and its false half. -/
@[trust_claim] def Bundle.split {variables : Nat} {context : Ctx} :
    (bits : List Nat) → (input : Builder variables) →
      (bindings : Builder.Bindings input depth context) → (active : Fin input.size) →
      Bounded input bits →
      Bundle input bindings (fun _ assignment =>
        matched (input.eval assignment active.val) (read input assignment bits) bits.length)
  | [], input, _, active, _ =>
      ⟨input, .refl input, [active.val], Bounded.cons active (Bounded.nil _),
        fun _ _ _ => (matched_nil _).symm⟩
  | bit :: rest, input, bindings, active, bounded =>
      let yes := Builder.Emitted.and input bindings active ⟨bit, bounded.head⟩
      let negated := Builder.Emitted.not yes.builder (bindings.extend yes.extension)
        (yes.extension.reference ⟨bit, bounded.head⟩)
      let no := Builder.Emitted.and negated.builder
        ((bindings.extend yes.extension).extend negated.extension)
        ((yes.extension.trans negated.extension).reference active) negated.root
      let toNo := yes.extension.trans (negated.extension.trans no.extension)
      let high := Bundle.split rest no.builder (bindings.extend toNo)
        (no.extension.reference (negated.extension.reference yes.root))
        (bounded.tail.extend toNo)
      let low := Bundle.split rest high.builder ((bindings.extend toNo).extend high.extension)
        (high.extension.reference no.root) ((bounded.tail.extend toNo).extend high.extension)
      ⟨low.builder, toNo.trans (high.extension.trans low.extension), high.roots ++ low.roots,
        (high.bounded.extend low.extension).append low.bounded,
        fun assignment valuation agree =>
          bundle_split_cons_correct bit rest input bindings active bounded yes negated no high low
            assignment valuation agree⟩

/-- A fragment's emitted references: whether every score leaf takes its path
condition, and the Booleans of what the fragment returns. -/
@[trust_claim] structure Pair {variables : Nat} (input : Builder variables) {context : Ctx}
    (bindings : Builder.Bindings input depth context) {ty : Ty} (bits : ty.denote base → List Bool)
    (meaning : Fragment.Valuation context → (Nat → Bool) → Bool × ty.denote base) where
  builder : Builder variables
  extension : Builder.Extension input builder
  guard : Fin builder.size
  values : List Nat
  bounded : Bounded builder values
  correct : ∀ assignment valuation, bindings.Agree assignment valuation →
    builder.eval assignment guard = (meaning valuation assignment).1 ∧
      read builder assignment values = bits (meaning valuation assignment).2

theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.Bounded.headD {variables : Nat} {builder : Builder variables} :
    {roots : List Nat} → Bounded builder roots → (fallback : Fin builder.size) →
      roots.headD fallback.val < builder.size
  | [], _, fallback => fallback.isLt
  | _ :: _, bounded, _ => bounded.head

/-- The reference of a Boolean fragment's value. -/
def Pair.value {variables : Nat} {input : Builder variables} {context : Ctx}
    {bindings : Builder.Bindings input depth context} {ty : Ty} {bits : ty.denote base → List Bool}
    {meaning : Fragment.Valuation context → (Nat → Bool) → Bool × ty.denote base}
    (pair : Pair input bindings bits meaning) : Fin pair.builder.size :=
  ⟨pair.values.headD pair.guard.val, pair.bounded.headD pair.guard⟩

/-- A Boolean's one reference reads the Boolean. -/
theorem value_correct {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (shape : Fragment.Shape .bool) (values : List Nat) (fallback : Nat) (value : Bool)
    (correct : read builder assignment values = shape.bits value) :
    builder.eval assignment (values.headD fallback) = value := by
  rw [Fragment.Shape.unique shape .bool] at correct
  cases values with
  | nil => exact nomatch correct
  | cons root rest => exact List.head_eq_of_cons_eq correct

theorem compileAt_bind_correct {context : Ctx} {leftGrade rightGrade : Grade}
    {ty : Ty} {firstCode : Code context leftGrade .bool} {bodyCode : Code (.bool :: context) rightGrade ty}
    (first : Fragment.Within depth firstCode) (body : Fragment.Within (depth + 1) bodyCode)
    {variables : Nat} {builder : Builder variables} {bindings : Builder.Bindings builder depth context}
    {active : Fin builder.size} {offset : Nat}
    (head : Pair builder bindings first.shape.bits
      (fun valuation assignment =>
        (builder.eval assignment active && (first.run offset valuation assignment).1,
          (first.run offset valuation assignment).2)))
    (tail : Pair head.builder ((bindings.extend head.extension).push head.value) body.shape.bits
      (fun valuation assignment =>
        (head.builder.eval assignment head.guard &&
            (body.run (offset + first.width) valuation assignment).1,
          (body.run (offset + first.width) valuation assignment).2)))
    (assignment : Nat → Bool) (valuation : Fragment.Valuation context)
    (agree : bindings.Agree assignment valuation) :
    tail.builder.eval assignment tail.guard =
        (builder.eval assignment active &&
          ((Fragment.Within.bind first body).run offset valuation assignment).1) ∧
      read tail.builder assignment tail.values =
        (Fragment.Within.bind first body).shape.bits
          ((Fragment.Within.bind first body).run offset valuation assignment).2 := by
  have headCorrect := head.correct assignment valuation agree
  have agreeTail := (agree.extend head.extension).push head.value _
    (value_correct head.builder assignment first.shape head.values head.guard.val _ headCorrect.2)
  have tailCorrect := tail.correct assignment _ agreeTail
  rw [tailCorrect.1, tailCorrect.2, headCorrect.1]
  exact ⟨Bool.and_assoc _ _ _, rfl⟩

theorem compileAt_score_correct {context : Ctx} {grade : Grade} {ty : Ty}
    {wVal : context ⊢ ℝ≥0} {bodyCode : Code (.unit :: context) grade ty}
    (weight : Fragment.Weight depth wVal) (body : Fragment.Within (depth + 1) bodyCode)
    {variables : Nat} {builder : Builder variables} {bindings : Builder.Bindings builder depth context}
    {active : Fin builder.size} {offset : Nat}
    (truth : Builder.Emitted builder bindings (fun _ _ => true))
    (leaves : Builder.Emitted truth.builder (bindings.extend truth.extension)
      (fun valuation assignment =>
        weight.run offset valuation assignment (truth.builder.eval assignment truth.root)))
    (reached : Builder.Emitted leaves.builder ((bindings.extend truth.extension).extend leaves.extension)
      (fun _ assignment =>
        leaves.builder.eval assignment ((truth.extension.trans leaves.extension).reference active) &&
          leaves.builder.eval assignment leaves.root))
    (tail : Pair reached.builder
      ((((bindings.extend truth.extension).extend leaves.extension).extend reached.extension).unit reached.root)
      body.shape.bits
      (fun valuation assignment =>
        (reached.builder.eval assignment reached.root &&
            (body.run (offset + weight.width) valuation assignment).1,
          (body.run (offset + weight.width) valuation assignment).2)))
    (assignment : Nat → Bool) (valuation : Fragment.Valuation context)
    (agree : bindings.Agree assignment valuation) :
    tail.builder.eval assignment tail.guard =
        (builder.eval assignment active &&
          ((Fragment.Within.score weight body).run offset valuation assignment).1) ∧
      read tail.builder assignment tail.values =
        (Fragment.Within.score weight body).shape.bits
          ((Fragment.Within.score weight body).run offset valuation assignment).2 := by
  have agreeTruth := agree.extend truth.extension
  have truthCorrect := truth.correct assignment valuation agree
  have leavesCorrect := leaves.correct assignment valuation agreeTruth
  have agreeLeaves := agreeTruth.extend leaves.extension
  have reachedCorrect := reached.correct assignment valuation agreeLeaves
  have tailCorrect :=
    tail.correct assignment _ ((agreeLeaves.extend reached.extension).unit reached.root)
  simp only [Builder.Extension.eval_reference] at reachedCorrect
  rw [truthCorrect] at leavesCorrect
  rw [tailCorrect.1, tailCorrect.2, reachedCorrect, leavesCorrect]
  exact ⟨Bool.and_assoc _ _ _, rfl⟩

theorem compileAt_branch_correct {context : Ctx} {ty : Ty}
    {cVal : context ⊢ 𝔹} {leftCode rightCode : Code (.unit :: context) .prob ty}
    (condition : Fragment.Boolean depth cVal)
    (left : Fragment.Within (depth + 1) leftCode) (right : Fragment.Within (depth + 1) rightCode)
    {variables : Nat} {builder : Builder variables} {bindings : Builder.Bindings builder depth context}
    {active : Fin builder.size} {offset : Nat}
    (tested : Builder.Emitted builder bindings (fun valuation _ => condition.eval valuation))
    (leftPair : Pair tested.builder
      ((bindings.extend tested.extension).unit (tested.extension.reference active)) left.shape.bits
      (fun valuation assignment =>
        (tested.builder.eval assignment (tested.extension.reference active) &&
            (left.run offset valuation assignment).1,
          (left.run offset valuation assignment).2)))
    (rightPair : Pair leftPair.builder
      (((bindings.extend tested.extension).extend leftPair.extension).unit
        ((tested.extension.trans leftPair.extension).reference active))
      right.shape.bits
      (fun valuation assignment =>
        (leftPair.builder.eval assignment ((tested.extension.trans leftPair.extension).reference active) &&
            (right.run (offset + left.width) valuation assignment).1,
          (right.run (offset + left.width) valuation assignment).2)))
    (guard : Builder.Emitted rightPair.builder
      (Builder.Bindings.extend (context := .unit :: _)
        (((bindings.extend tested.extension).extend leftPair.extension).unit
          ((tested.extension.trans leftPair.extension).reference active))
        rightPair.extension)
      (fun _ assignment =>
        cond (rightPair.builder.eval assignment ((leftPair.extension.trans rightPair.extension).reference tested.root))
          (rightPair.builder.eval assignment (rightPair.extension.reference leftPair.guard))
          (rightPair.builder.eval assignment rightPair.guard)))
    (chosen : Bundle guard.builder
      ((Builder.Bindings.extend (context := .unit :: _)
        (((bindings.extend tested.extension).extend leftPair.extension).unit
          ((tested.extension.trans leftPair.extension).reference active))
        rightPair.extension).extend guard.extension)
      (fun _ assignment =>
        List.zipWith (fun high low =>
            cond (guard.builder.eval assignment
              (guard.extension.reference ((leftPair.extension.trans rightPair.extension).reference tested.root)))
              high low)
          (read guard.builder assignment leftPair.values)
          (read guard.builder assignment rightPair.values)))
    (assignment : Nat → Bool) (valuation : Fragment.Valuation context)
    (agree : bindings.Agree assignment valuation) :
    chosen.builder.eval assignment (chosen.extension.reference guard.root) =
        (builder.eval assignment active &&
          ((Fragment.Within.branch condition left right).run offset valuation assignment).1) ∧
      read chosen.builder assignment chosen.roots =
        (Fragment.Within.branch condition left right).shape.bits
          ((Fragment.Within.branch condition left right).run offset valuation assignment).2 := by
  let toLeft := tested.extension.trans leftPair.extension
  have agreeTested := agree.extend tested.extension
  have testedCorrect := tested.correct assignment valuation agree
  have leftCorrect := leftPair.correct assignment _
    (agreeTested.unit (tested.extension.reference active))
  have agreeRight := (agreeTested.extend leftPair.extension).unit (toLeft.reference active)
  have rightCorrect := rightPair.correct assignment _ agreeRight
  have agreeGuard := agreeRight.extend rightPair.extension
  have guardCorrect := guard.correct assignment _ agreeGuard
  have chosenCorrect := chosen.correct assignment _ (agreeGuard.extend guard.extension)
  have rightValues := rightCorrect.2.trans (congrFun
    (congrArg Fragment.Shape.bits (Fragment.Shape.unique right.shape left.shape)) _)
  simp only [Builder.Extension.eval_reference] at guardCorrect
  rw [read_extend (rightPair.extension.trans guard.extension) assignment _ leftPair.bounded,
    read_extend guard.extension assignment _ rightPair.bounded] at chosenCorrect
  simp only [Builder.Extension.eval_reference] at chosenCorrect
  rw [leftCorrect.2, rightValues, testedCorrect,
    zipWith_cond _ _ _ ((Fragment.Shape.bits_length _ _).trans
      (Fragment.Shape.bits_length _ _).symm)] at chosenCorrect
  rw [Builder.Extension.eval_reference, guardCorrect, chosenCorrect, testedCorrect,
    leftCorrect.1, rightCorrect.1]
  simp only [Builder.Extension.eval_reference, Fragment.Within.run, Fragment.Within.shape]
  cases condition.eval valuation <;> cases builder.eval assignment active <;> exact ⟨rfl, rfl⟩

theorem compileAt_draw_correct {context : Ctx} {grade : Grade} {ty : Ty}
    {count : Nat} (lanes : NeZero count) {place : LiteralPlace}
    {weights : context ⊢ Ty.tensor [count] (.real .nonneg)}
    {bodyCode : Code (Ty.index [count] :: context) grade ty}
    (table : Fragment.Table depth (Fragment.rowForm place count) weights)
    (body : Fragment.Within (depth + 1) bodyCode)
    {variables : Nat} {builder : Builder variables} {bindings : Builder.Bindings builder depth context}
    {active : Fin builder.size} {offset : Nat}
    (falsity : Builder.Emitted builder bindings (fun _ _ => false))
    (truth : Builder.Emitted falsity.builder (bindings.extend falsity.extension) (fun _ _ => true))
    (rows : Bundles truth.builder (bindings.extend (falsity.extension.trans truth.extension))
      (fun _ assignment => rowBits (Fragment.bitWidth count) count table.rows offset assignment))
    (chosen : Bundle rows.builder
      ((bindings.extend (falsity.extension.trans truth.extension)).extend rows.extension)
      (fun valuation assignment => table.chosen valuation (rows.items.map (read rows.builder assignment))))
    (tail : Pair chosen.builder
      ((bindings.extend ((falsity.extension.trans truth.extension).trans (rows.extension.trans chosen.extension))).lane
        (((falsity.extension.trans truth.extension).trans (rows.extension.trans chosen.extension)).reference active)
        chosen.roots chosen.bounded)
      body.shape.bits
      (fun valuation assignment =>
        (chosen.builder.eval assignment
            (((falsity.extension.trans truth.extension).trans (rows.extension.trans chosen.extension)).reference active) &&
            (body.run (offset + Run.Rows.width table.rows) valuation assignment).1,
          (body.run (offset + Run.Rows.width table.rows) valuation assignment).2)))
    (assignment : Nat → Bool) (valuation : Fragment.Valuation context)
    (agree : bindings.Agree assignment valuation) :
    tail.builder.eval assignment tail.guard =
        (builder.eval assignment active &&
          ((Fragment.Within.draw lanes table body).run offset valuation assignment).1) ∧
      read tail.builder assignment tail.values =
        (Fragment.Within.draw lanes table body).shape.bits
          ((Fragment.Within.draw lanes table body).run offset valuation assignment).2 := by
  let toTruth := falsity.extension.trans truth.extension
  let toChosen := toTruth.trans (rows.extension.trans chosen.extension)
  have rowsCorrect := rows.correct assignment valuation (agree.extend toTruth)
  have chosenCorrect := chosen.correct assignment valuation
    ((agree.extend toTruth).extend rows.extension)
  rw [rowsCorrect,
    table.chosen_eq (Fragment.bitWidth count) valuation _ (rowBits_width _ _ _ _ _)
      (by
        rw [rowBits_length, Fragment.Table.rows, List.length_map]
        exact table.candidates_length),
    rowBits_getD _ _ _ _ _ _
      (by
        rw [Fragment.Table.rows, List.length_map, table.candidates_length]
        exact table.position_lt valuation)] at chosenCorrect
  have tailCorrect := tail.correct assignment _
    ((agree.extend toChosen).lane (toChosen.reference active) chosen.roots chosen.bounded
      (@Fin.ofNat count lanes
        (Run.Rows.lane table.rows offset assignment (table.position valuation)), ())
      chosenCorrect)
  rw [Builder.Extension.eval_reference] at tailCorrect
  exact tailCorrect

set_option backward.proofsInPublic true in
/-- Compile a fragment whose inputs start at `offset`. `active` refers to the
guard reached before the fragment, and the guard returned is `active` and the
fragment's own: each score leaf's constraint is conjoined as the program
reaches it, so the conjunction grows in the order of the inputs. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.compileAt
    {depth : Nat} {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
    (fragment : Fragment.Within depth source)
    {variables : Nat} (builder : Builder variables) (bindings : Builder.Bindings builder depth context)
    (active : Fin builder.size) (offset : Nat) (fits : offset + fragment.width ≤ variables) :
    Pair builder bindings fragment.shape.bits
      (fun valuation assignment =>
        (builder.eval assignment active && (fragment.run offset valuation assignment).1,
          (fragment.run offset valuation assignment).2)) :=
  match fragment with
  | .ret output =>
      let returned := output.compile builder bindings
      ⟨returned.builder, returned.extension, returned.extension.reference active, returned.roots,
        returned.bounded, fun assignment valuation agree => by
          refine ⟨?_, ?_⟩
          · rw [Builder.Extension.eval_reference]
            exact (Bool.and_true _).symm
          · rw [Fragment.Within.shape_ret]
            exact returned.correct assignment valuation agree⟩
  | .flip _ =>
      let drawn := Builder.Emitted.coordinate builder bindings
        ⟨offset, by simp only [Fragment.Within.width] at fits; omega⟩
      ⟨drawn.builder, drawn.extension, drawn.extension.reference active, [drawn.root.val],
        Bounded.cons drawn.root (Bounded.nil _),
        fun assignment valuation agree => by
          refine ⟨?_, ?_⟩
          · rw [Builder.Extension.eval_reference]
            exact (Bool.and_true _).symm
          · refine congrArg (fun value => [value]) ?_
            rw [drawn.correct assignment valuation agree]
            rfl⟩
  | .bind first body =>
      let head :=
        first.compileAt builder bindings active offset
          (by simp only [Fragment.Within.width] at fits; omega)
      let tail :=
        body.compileAt head.builder ((bindings.extend head.extension).push head.value) head.guard
          (offset + first.width) (by simp only [Fragment.Within.width] at fits; omega)
      ⟨tail.builder, head.extension.trans tail.extension, tail.guard, tail.values, tail.bounded,
        fun assignment valuation agree =>
          compileAt_bind_correct first body head tail assignment valuation agree⟩
  | .score weight body =>
      let truth := Builder.Emitted.constant builder bindings true
      let leaves :=
        weight.compile truth.builder (bindings.extend truth.extension) truth.root offset
          (by simp only [Fragment.Within.width] at fits; omega)
      let toLeaves := truth.extension.trans leaves.extension
      let reached := Builder.Emitted.and leaves.builder
        ((bindings.extend truth.extension).extend leaves.extension) (toLeaves.reference active)
        leaves.root
      let tail :=
        body.compileAt reached.builder
          ((((bindings.extend truth.extension).extend leaves.extension).extend
            reached.extension).unit reached.root)
          reached.root (offset + weight.width) (by simp only [Fragment.Within.width] at fits; omega)
      ⟨tail.builder,
        truth.extension.trans (leaves.extension.trans (reached.extension.trans tail.extension)),
        tail.guard, tail.values, tail.bounded,
        fun assignment valuation agree =>
          compileAt_score_correct weight body truth leaves reached tail assignment valuation agree⟩
  | .branch condition left right =>
      let tested := condition.compile builder bindings
      let leftPair :=
        left.compileAt tested.builder
          ((bindings.extend tested.extension).unit (tested.extension.reference active))
          (tested.extension.reference active) offset
          (by simp only [Fragment.Within.width] at fits; omega)
      let toLeft := tested.extension.trans leftPair.extension
      let rightPair :=
        right.compileAt leftPair.builder
          (((bindings.extend tested.extension).extend leftPair.extension).unit
            (toLeft.reference active))
          (toLeft.reference active) (offset + left.width)
          (by simp only [Fragment.Within.width] at fits; omega)
      let toRight := leftPair.extension.trans rightPair.extension
      let rightBindings := Builder.Bindings.extend (context := .unit :: _)
        (((bindings.extend tested.extension).extend leftPair.extension).unit
          (toLeft.reference active)) rightPair.extension
      let guard := Builder.Emitted.ite rightPair.builder rightBindings
        (toRight.reference tested.root) (rightPair.extension.reference leftPair.guard)
        rightPair.guard
      let chosen := Bundle.mux leftPair.values rightPair.values guard.builder
        (rightBindings.extend guard.extension)
        (guard.extension.reference (toRight.reference tested.root))
        (leftPair.bounded.extend (rightPair.extension.trans guard.extension))
        (rightPair.bounded.extend guard.extension)
      ⟨chosen.builder,
        tested.extension.trans (leftPair.extension.trans
          (rightPair.extension.trans (guard.extension.trans chosen.extension))),
        chosen.extension.reference guard.root, chosen.roots, chosen.bounded,
        fun assignment valuation agree =>
          compileAt_branch_correct condition left right tested leftPair rightPair guard chosen
            assignment valuation agree⟩
  | .lift body =>
      let inner := body.compileAt builder bindings active offset fits
      ⟨inner.builder, inner.extension, inner.guard, inner.values, inner.bounded, inner.correct⟩
  | .draw (count := count) lanes table body =>
      let falsity := Builder.Emitted.constant builder bindings false
      let truth := Builder.Emitted.constant falsity.builder (bindings.extend falsity.extension) true
      let toTruth := falsity.extension.trans truth.extension
      let rows := Bundles.rows (Fragment.bitWidth count) count table.rows truth.builder
        (bindings.extend toTruth) (truth.extension.reference falsity.root) truth.root
        (fun assignment => (truth.extension.eval_reference assignment falsity.root).trans
          (Builder.Emitted.constant_eval builder bindings false assignment))
        (Builder.Emitted.constant_eval falsity.builder (bindings.extend falsity.extension) true)
        offset (by simp only [Fragment.Within.width] at fits; omega)
      let chosen := table.select rows.items rows.builder
        ((bindings.extend toTruth).extend rows.extension) rows.bounded
      let toChosen := toTruth.trans (rows.extension.trans chosen.extension)
      let tail :=
        body.compileAt chosen.builder
          ((bindings.extend toChosen).lane (toChosen.reference active) chosen.roots chosen.bounded)
          (toChosen.reference active) (offset + Run.Rows.width table.rows)
          (by simp only [Fragment.Within.width] at fits; omega)
      ⟨tail.builder, toChosen.trans tail.extension, tail.guard, tail.values, tail.bounded,
        fun assignment valuation agree =>
          compileAt_draw_correct lanes table body falsity truth rows chosen tail assignment
            valuation agree⟩

/-- The boundary inputs: one per coordinate of the context outside the
fragment, bound to the Booleans of that context. A finite value bound outside
the fragment has no digits here, and the fragment does not read it. -/
@[trust_claim] structure Boundary {variables : Nat} (input : Builder variables) (context : Ctx)
    (offset : Nat) where
  builder : Builder variables
  extension : Builder.Extension input builder
  bindings : Builder.Bindings builder 0 context
  correct : ∀ assignment environment,
    (∀ position, position < context.length →
      assignment (offset + position) = Run.boundaryTarget context environment position) →
    bindings.Agree assignment (Fragment.Valuation.of environment)

/-- A boundary extended by one head coordinate agrees with the environment at
the head and wherever its tail agrees. It is stated apart from `boundary`:
splitting the variable inside the recursive definition reverts the recursive
call, and the kernel then exhausts its recursion depth checking the result. -/
theorem boundary_cons_agree {variables : Nat} (input : Builder variables) {ty : Ty} {rest : Ctx}
    (offset : Nat) (below : offset < variables)
    (tail : Boundary
      (Builder.Emitted.coordinate input (Builder.Bindings.empty input) ⟨offset, below⟩).builder rest
      (offset + 1))
    (assignment : Nat → Bool) (environment : Env base (ty :: rest))
    (agree : ∀ position,
      position < (ty :: rest).length →
        assignment (offset + position) = Run.boundaryTarget (ty :: rest) environment position) :
    Builder.Bindings.Agree
      (tail.bindings.cons (ty := ty)
        (tail.extension.reference
          (Builder.Emitted.coordinate input (Builder.Bindings.empty input) ⟨offset, below⟩).root)
        [] (Bounded.nil _) 0)
      assignment (Fragment.Valuation.of environment) where
  bool := fun bound => by
    cases bound with
    | head =>
        change tail.builder.eval assignment (tail.extension.reference
          (Builder.Emitted.coordinate input (Builder.Bindings.empty input) ⟨offset, below⟩).root) = _
        rw [Builder.Extension.eval_reference]
        have first := agree 0 (by simp)
        rw [Nat.add_zero] at first
        exact (input.push_variable ⟨offset, below⟩ assignment).trans first
    | tail bound =>
        refine (tail.correct assignment environment.2 ?_).bool bound
        intro position below
        have shifted := agree (position + 1) (by simp only [List.length_cons]; omega)
        rw [show offset + (position + 1) = offset + 1 + position by omega] at shifted
        exact shifted
  index := fun bound inside => absurd inside (Nat.not_lt_zero _)

/-- Emit the boundary inputs from `offset`. -/
@[trust_claim] def boundary {variables : Nat} (input : Builder variables) :
    (context : Ctx) →
      (offset : Nat) →
      offset + context.length ≤ variables →
      Boundary input context offset
  | [], _, _ =>
      ⟨input, .refl input, Builder.Bindings.empty input,
        fun _ _ _ => ⟨(fun bound => nomatch bound), fun bound => nomatch bound⟩⟩
  | _ :: rest, offset, fits =>
      have below : offset < variables := by simp only [List.length_cons] at fits; omega
      let head := Builder.Emitted.coordinate input (Builder.Bindings.empty input) ⟨offset, below⟩
      let tail :=
        boundary head.builder rest (offset + 1) (by simp only [List.length_cons] at fits; omega)
      ⟨tail.builder, head.extension.trans tail.extension,
        tail.bindings.cons (tail.extension.reference head.root) [] (Bounded.nil _) 0,
        boundary_cons_agree input offset below tail⟩

/-- The emitted circuit and its accepting references: one per bit pattern of
the value the fragment returns, in the order of `patterns`. -/
@[trust_claim] structure Accepting (outer : Ctx) (variables : Nat) {ty : Ty}
    (shape : Fragment.Shape ty)
    (meaning : Fragment.Valuation outer → (Nat → Bool) → Bool × ty.denote base) where
  builder : Builder variables
  root : Fin builder.size
  roots : List Nat
  bounded : Bounded builder roots
  correct : ∀ assignment environment,
    (∀ position, position < outer.length →
      assignment position = Run.boundaryTarget outer environment position) →
    read builder assignment roots =
      matched (meaning (Fragment.Valuation.of environment) assignment).1
        (shape.bits (meaning (Fragment.Valuation.of environment) assignment).2) shape.width

/-- A pattern's reference is one of the references, or the fallback. -/
theorem lookup_bound {variables : Nat} {builder : Builder variables} :
    (keys : List (List Bool)) → (roots : List Nat) → Bounded builder roots →
      (fallback : Fin builder.size) → (pattern : List Bool) →
      (((keys.zip roots).lookup pattern).getD fallback.val) < builder.size
  | [], _, _, fallback, _ => fallback.isLt
  | _ :: _, [], _, fallback, _ => fallback.isLt
  | key :: keys, root :: roots, bounded, fallback, pattern => by
      have rest := lookup_bound keys roots bounded.tail fallback pattern
      simp only [List.zip_cons_cons, List.lookup_cons]
      cases pattern == key
      · exact rest
      · exact bounded.head

/-- A pattern's reference reads what the pattern's place in the list reads. -/
theorem lookup_read {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (expected : List Bool → Bool) :
    (keys : List (List Bool)) → (roots : List Nat) →
      read builder assignment roots = keys.map expected → (fallback : Nat) →
      (pattern : List Bool) → pattern ∈ keys →
      builder.eval assignment (((keys.zip roots).lookup pattern).getD fallback) = expected pattern
  | [], _, _, _, _, member => nomatch member
  | _ :: _, [], same, _, _, _ => nomatch same
  | key :: keys, root :: roots, same, fallback, pattern, member => by
      have first : builder.eval assignment root = expected key := List.head_eq_of_cons_eq same
      have rest := lookup_read builder assignment expected keys roots
        (List.tail_eq_of_cons_eq same) fallback pattern
      simp only [List.zip_cons_cons, List.lookup_cons]
      cases found : pattern == key
      · cases member with
        | head => simp at found
        | tail _ inner => exact rest inner
      · rw [eq_of_beq found]
        exact first

/-- The accepting reference of a bit pattern. -/
def Accepting.accept {outer : Ctx} {variables : Nat} {ty : Ty} {shape : Fragment.Shape ty}
    {meaning : Fragment.Valuation outer → (Nat → Bool) → Bool × ty.denote base}
    (accepting : Accepting outer variables shape meaning) (pattern : List Bool) :
    Fin accepting.builder.size :=
  ⟨(((patterns shape.width).zip accepting.roots).lookup pattern).getD accepting.root.val,
    lookup_bound _ _ accepting.bounded accepting.root pattern⟩

/-- Emit a closed fragment's circuit after its boundary inputs. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.accepting {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source) :
    Accepting outer (outer.length + fragment.width) fragment.shape
      (fun valuation assignment => fragment.run outer.length valuation assignment) :=
  let edge := boundary (Builder.empty (outer.length + fragment.width)) outer 0 (by omega)
  let truth := Builder.Emitted.constant edge.builder edge.bindings true
  let pair := fragment.compileAt truth.builder (edge.bindings.extend truth.extension) truth.root
    outer.length (by omega)
  let all := Bundle.split pair.values pair.builder
    ((edge.bindings.extend truth.extension).extend pair.extension) pair.guard pair.bounded
  { builder := all.builder
    root :=
      ⟨all.roots.headD (all.extension.reference pair.guard).val,
        all.bounded.headD (all.extension.reference pair.guard)⟩
    roots := all.roots
    bounded := all.bounded
    correct := fun assignment environment agree => by
      have agreeEdge :=
        edge.correct assignment environment
          (fun position below => by rw [Nat.zero_add]; exact agree position below)
      have truthCorrect := truth.correct assignment _ agreeEdge
      have agreeTruth := agreeEdge.extend truth.extension
      have pairCorrect := pair.correct assignment _ agreeTruth
      have allCorrect := all.correct assignment _ (agreeTruth.extend pair.extension)
      have length : pair.values.length = fragment.shape.width := by
        have same := congrArg List.length pairCorrect.2
        rw [Fragment.Shape.bits_length] at same
        exact (List.length_map _).symm.trans same
      rw [pairCorrect.1, pairCorrect.2, truthCorrect] at allCorrect
      exact allCorrect.trans (congrArg (matched _ _) length) }

/-- A compiled fragment: its circuit, what each circuit input stands for, and
the operation whose count is the mass returning each bit pattern. -/
@[trust_claim] structure Compiled (outer : Ctx) where
  circuit : Circuit
  inputs : Array (Run.Input outer)
  accept : List Bool → Nat

/-- Compile a fragment closed over `outer`. Compilation is structural, so a
closed program's circuit reduces by `rfl`. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.compile {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source) :
    Compiled outer :=
  let accepting := fragment.accepting
  { circuit := accepting.builder.circuit accepting.root
    inputs :=
      ((List.range outer.length).map Run.Input.boundary ++
        fragment.inputs (Run.Frame.root outer)).toArray
    accept := fun pattern => (accepting.accept pattern).val }

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.compile_valid {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source) :
    fragment.compile.circuit.Valid :=
  Builder.circuit_valid _ _

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.compile_variables
    {outer : Ctx} {grade : Grade} {ty : Ty} {source : Code outer grade ty}
    (fragment : Fragment source) :
    fragment.compile.circuit.variables = fragment.compile.inputs.size := by
  simp [Fragment.compile, Builder.circuit, fragment.inputs_length]

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.accept_bound {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source)
    (pattern : List Bool) :
    fragment.compile.accept pattern < fragment.compile.circuit.operations.size :=
  Nat.lt_of_lt_of_eq (fragment.accepting.accept pattern).isLt
    fragment.accepting.builder.size_operations.symm

/-- Where the boundary inputs carry the environment, each accepting operation
is true exactly when every score leaf takes its path condition and the
fragment returns the value with that bit pattern. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.compile_accept {outer : Ctx}
    {grade : Grade} {ty : Ty} {source : Code outer grade ty} (fragment : Fragment source)
    (assignment : Nat → Bool) (environment : Env base outer)
    (agree : ∀ position,
      position < outer.length → assignment position = Run.boundaryTarget outer environment position)
    (pattern : List Bool) (length : pattern.length = fragment.shape.width) :
    fragment.compile.circuit.evalAt assignment (fragment.compile.accept pattern) =
      ((fragment.run outer.length (Fragment.Valuation.of environment) assignment).1 &&
        (fragment.shape.bits
            (fragment.run outer.length (Fragment.Valuation.of environment) assignment).2 ==
          pattern)) := by
  change (fragment.accepting.builder.circuit fragment.accepting.root).evalAt
    assignment (fragment.accepting.accept pattern) = _
  rw [Builder.circuit_evalAt _ _ _ _ (fragment.accepting.accept pattern).isLt]
  exact lookup_read fragment.accepting.builder assignment _ _ _
    (fragment.accepting.correct assignment environment agree) _ pattern
    (length ▸ mem_patterns pattern)

end RePPL.Inference.Circuits.Discrete.Compile
