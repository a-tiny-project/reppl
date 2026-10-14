import RePPL.Ag.Reflection.DiscreteCertificate.Builder
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete

open Problib.Inference.KnowledgeCompilation
open RePPL.Ch
open RePPL.Ch.Semantics (base)

/-! Compilation emits one circuit per fragment. The circuit's inputs are the
coordinates of the environment outside the fragment, then the fragment's own
draws and score leaves. Two operations accept: one where every score leaf
takes its path condition and the fragment returns true, one where it returns
false. -/

/-- Compile Boolean syntax to one reference. -/
@[trust_claim] def Boolean.compile {context : Ctx} {value : context ⊢ 𝔹}
    (expression : Boolean value) {variables : Nat} (builder : Builder variables)
    (bindings : Bindings builder context) :
    Emitted builder bindings (fun valuation _ => expression.eval valuation) :=
  match expression with
  | .var bound => ⟨builder, .refl builder, bindings bound, fun _ _ agree => agree bound⟩
  | .literal given => (Emitted.constant builder bindings given).congr (fun _ _ _ => rfl)
  | .ite condition left right =>
      let first := condition.compile builder bindings
      let second := left.compile first.builder (bindings.extend first.extension)
      let third := right.compile second.builder
        ((bindings.extend first.extension).extend second.extension)
      let chosen := Emitted.ite third.builder
        (((bindings.extend first.extension).extend second.extension).extend third.extension)
        ((second.extension.trans third.extension).reference first.root)
        (third.extension.reference second.root) third.root
      (first.after (second.after (third.after chosen))).congr
        (fun assignment valuation agree => by
          have firstCorrect := first.correct assignment valuation agree
          have secondCorrect := second.correct assignment valuation
            (agree.extend first.extension)
          have thirdCorrect := third.correct assignment valuation
            ((agree.extend first.extension).extend second.extension)
          simp only [Extension.eval_reference, firstCorrect, secondCorrect, thirdCorrect]
          rfl)

/-- Compile a weight's leaf constraints to one reference. `active` refers to
the condition of the path that reached the weight. -/
@[trust_claim] def Weight.compile {context : Ctx} {weight : context ⊢ ℝ≥0}
    (expression : Weight weight) {variables : Nat} (builder : Builder variables)
    (bindings : Bindings builder context) (active : Fin builder.operations.size)
    (offset : Nat) (fits : offset + expression.width ≤ variables) :
    Emitted builder bindings (fun valuation assignment =>
      expression.run offset valuation assignment (builder.eval assignment active)) :=
  match expression with
  | .literal _ | .parameter _ =>
      let leaf := Emitted.coordinate builder bindings ⟨offset, by simp only [width] at fits; omega⟩
      (leaf.after (Emitted.beq leaf.builder (bindings.extend leaf.extension) leaf.root
          (leaf.extension.reference active))).congr
        (fun assignment valuation agree => by
          simp only [Extension.eval_reference, leaf.correct assignment valuation agree]
          rfl)
  | .ite condition high low =>
      let tested := condition.compile builder bindings
      let falsity := Emitted.constant tested.builder (bindings.extend tested.extension) false
      let toTested := tested.extension.trans falsity.extension
      let highActive := Emitted.ite falsity.builder
        ((bindings.extend tested.extension).extend falsity.extension)
        (falsity.extension.reference tested.root) (toTested.reference active) falsity.root
      let lowActive := Emitted.ite highActive.builder
        (((bindings.extend tested.extension).extend falsity.extension).extend
          highActive.extension)
        (highActive.extension.reference (falsity.extension.reference tested.root))
        (highActive.extension.reference falsity.root)
        (highActive.extension.reference (toTested.reference active))
      let highBindings :=
        (((bindings.extend tested.extension).extend falsity.extension).extend
          highActive.extension).extend lowActive.extension
      let highGuard := high.compile lowActive.builder highBindings
        (lowActive.extension.reference highActive.root) offset
        (by simp only [width] at fits; omega)
      let lowGuard := low.compile highGuard.builder (highBindings.extend highGuard.extension)
        (highGuard.extension.reference lowActive.root) (offset + high.width)
        (by simp only [width] at fits; omega)
      let both := Emitted.and lowGuard.builder
        ((highBindings.extend highGuard.extension).extend lowGuard.extension)
        (lowGuard.extension.reference highGuard.root) lowGuard.root
      (tested.after (falsity.after (highActive.after (lowActive.after
          (highGuard.after (lowGuard.after both)))))).congr
        (fun assignment valuation agree => by
          have agreeTested := agree.extend tested.extension
          have agreeFalsity := agreeTested.extend falsity.extension
          have agreeHigh := agreeFalsity.extend highActive.extension
          have agreeLow := agreeHigh.extend lowActive.extension
          have testedCorrect := tested.correct assignment valuation agree
          have falsityCorrect := falsity.correct assignment valuation agreeTested
          have highActiveCorrect := highActive.correct assignment valuation agreeFalsity
          have lowActiveCorrect := lowActive.correct assignment valuation agreeHigh
          have highCorrect := highGuard.correct assignment valuation agreeLow
          have lowCorrect := lowGuard.correct assignment valuation
            (agreeLow.extend highGuard.extension)
          simp only [Extension.eval_reference] at highActiveCorrect lowActiveCorrect
          simp only [Extension.eval_reference, highCorrect, lowCorrect, highActiveCorrect,
            lowActiveCorrect, testedCorrect, falsityCorrect, Weight.run]
          cases builder.eval assignment active <;>
            cases condition.eval valuation <;> rfl)

/-- A fragment's two emitted references: whether every score leaf takes its
path condition, and what the fragment returns. -/
@[trust_claim] structure Pair {variables : Nat} (input : Builder variables) {context : Ctx}
    (bindings : Bindings input context)
    (meaning : Valuation context → (Nat → Bool) → Bool × Bool) where
  builder : Builder variables
  extension : Extension input builder
  guard : Fin builder.operations.size
  value : Fin builder.operations.size
  correct : ∀ assignment valuation, bindings.Agree assignment valuation →
    builder.eval assignment guard = (meaning valuation assignment).1 ∧
      builder.eval assignment value = (meaning valuation assignment).2

/-- Compile a fragment whose inputs start at `offset`. -/
@[trust_claim] def Fragment.compileAt {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    (fragment : Fragment source) {variables : Nat} (builder : Builder variables)
    (bindings : Bindings builder context) (offset : Nat)
    (fits : offset + fragment.width ≤ variables) :
    Pair builder bindings (fun valuation assignment =>
      fragment.run offset valuation assignment) :=
  match fragment with
  | .ret expression =>
      let truth := Emitted.constant builder bindings true
      let returned := expression.compile truth.builder (bindings.extend truth.extension)
      ⟨returned.builder, truth.extension.trans returned.extension,
        returned.extension.reference truth.root, returned.root,
        fun assignment valuation agree => by
          refine ⟨?_, returned.correct assignment valuation (agree.extend truth.extension)⟩
          rw [Extension.eval_reference, truth.correct assignment valuation agree]
          rfl⟩
  | .flip _ =>
      let drawn := Emitted.coordinate builder bindings
        ⟨offset, by simp only [Fragment.width] at fits; omega⟩
      let truth := Emitted.constant drawn.builder (bindings.extend drawn.extension) true
      ⟨truth.builder, drawn.extension.trans truth.extension, truth.root,
        truth.extension.reference drawn.root,
        fun assignment valuation agree => by
          refine ⟨truth.correct assignment valuation (agree.extend drawn.extension), ?_⟩
          rw [Extension.eval_reference, drawn.correct assignment valuation agree]
          rfl⟩
  | .bind first body =>
      let head := first.compileAt builder bindings offset
        (by simp only [Fragment.width] at fits; omega)
      let tail := body.compileAt head.builder
        ((bindings.extend head.extension).cons head.value) (offset + first.width)
        (by simp only [Fragment.width] at fits; omega)
      let both := Emitted.and tail.builder
        (Bindings.extend (context := .bool :: _)
          ((bindings.extend head.extension).cons head.value) tail.extension)
        (tail.extension.reference head.guard) tail.guard
      ⟨both.builder, head.extension.trans (tail.extension.trans both.extension), both.root,
        both.extension.reference tail.value,
        fun assignment valuation agree => by
          have headCorrect := head.correct assignment valuation agree
          have agreeTail := (agree.extend head.extension).bool head.value _ headCorrect.2
          have tailCorrect := tail.correct assignment _ agreeTail
          have bothCorrect := both.correct assignment _ (agreeTail.extend tail.extension)
          simp only [Extension.eval_reference] at bothCorrect
          rw [bothCorrect, Extension.eval_reference, headCorrect.1, tailCorrect.1,
            tailCorrect.2]
          exact ⟨rfl, rfl⟩⟩
  | .score weight body =>
      let truth := Emitted.constant builder bindings true
      let leaves := weight.compile truth.builder (bindings.extend truth.extension) truth.root
        offset (by simp only [Fragment.width] at fits; omega)
      let tail := body.compileAt leaves.builder
        ((bindings.extend truth.extension).extend leaves.extension).unit
        (offset + weight.width) (by simp only [Fragment.width] at fits; omega)
      let both := Emitted.and tail.builder
        (Bindings.extend (context := .unit :: _)
          ((bindings.extend truth.extension).extend leaves.extension).unit tail.extension)
        (tail.extension.reference leaves.root) tail.guard
      ⟨both.builder,
        truth.extension.trans (leaves.extension.trans (tail.extension.trans both.extension)),
        both.root, both.extension.reference tail.value,
        fun assignment valuation agree => by
          have agreeTruth := agree.extend truth.extension
          have truthCorrect := truth.correct assignment valuation agree
          have leavesCorrect := leaves.correct assignment valuation agreeTruth
          have agreeTail := (agreeTruth.extend leaves.extension).unit
          have tailCorrect := tail.correct assignment _ agreeTail
          have bothCorrect := both.correct assignment _ (agreeTail.extend tail.extension)
          simp only [Extension.eval_reference] at bothCorrect
          rw [truthCorrect] at leavesCorrect
          rw [bothCorrect, Extension.eval_reference, leavesCorrect, tailCorrect.1,
            tailCorrect.2]
          exact ⟨rfl, rfl⟩⟩
  | .branch condition left right =>
      let tested := condition.compile builder bindings
      let leftPair := left.compileAt tested.builder (bindings.extend tested.extension).unit
        offset (by simp only [Fragment.width] at fits; omega)
      let rightPair := right.compileAt leftPair.builder
        ((bindings.extend tested.extension).extend leftPair.extension).unit
        (offset + left.width) (by simp only [Fragment.width] at fits; omega)
      let toRight := leftPair.extension.trans rightPair.extension
      let rightBindings := Bindings.extend (context := .unit :: _)
        ((bindings.extend tested.extension).extend leftPair.extension).unit rightPair.extension
      let guard := Emitted.ite rightPair.builder rightBindings
        (toRight.reference tested.root) (rightPair.extension.reference leftPair.guard)
        rightPair.guard
      let value := Emitted.ite guard.builder (rightBindings.extend guard.extension)
        (guard.extension.reference (toRight.reference tested.root))
        (guard.extension.reference (rightPair.extension.reference leftPair.value))
        (guard.extension.reference rightPair.value)
      ⟨value.builder,
        tested.extension.trans (leftPair.extension.trans
          (rightPair.extension.trans (guard.extension.trans value.extension))),
        value.extension.reference guard.root, value.root,
        fun assignment valuation agree => by
          have agreeTested := agree.extend tested.extension
          have testedCorrect := tested.correct assignment valuation agree
          have leftCorrect := leftPair.correct assignment _ agreeTested.unit
          have agreeRight := (agreeTested.extend leftPair.extension).unit
          have rightCorrect := rightPair.correct assignment _ agreeRight
          have agreeGuard := agreeRight.extend rightPair.extension
          have guardCorrect := guard.correct assignment _ agreeGuard
          have valueCorrect := value.correct assignment _ (agreeGuard.extend guard.extension)
          simp only [Extension.eval_reference] at guardCorrect valueCorrect
          rw [Extension.eval_reference, guardCorrect, valueCorrect, testedCorrect,
            leftCorrect.1, leftCorrect.2, rightCorrect.1, rightCorrect.2]
          simp only [Fragment.run]
          cases condition.eval valuation <;> exact ⟨rfl, rfl⟩⟩
  | .lift body =>
      let inner := body.compileAt builder bindings offset fits
      ⟨inner.builder, inner.extension, inner.guard, inner.value, inner.correct⟩

/-- The boundary inputs: one per coordinate of the context outside the
fragment, bound to the Booleans of that context. -/
@[trust_claim] structure Boundary {variables : Nat} (input : Builder variables) (context : Ctx)
    (offset : Nat) where
  builder : Builder variables
  extension : Extension input builder
  bindings : Bindings builder context
  correct : ∀ assignment environment,
    (∀ position, position < context.length →
      assignment (offset + position) = boundaryTarget context environment position) →
    bindings.Agree assignment (Valuation.of environment)

/-- A boundary extended by one head coordinate agrees with the environment at
the head and wherever its tail agrees. It is stated apart from `boundary`:
splitting the variable inside the recursive definition reverts the recursive
call, and the kernel then exhausts its recursion depth checking the result. -/
theorem boundary_cons_agree {variables : Nat} (input : Builder variables) {ty : Ty}
    {rest : Ctx} (offset : Nat) (below : offset < variables)
    (tail : Boundary (Emitted.coordinate input (Bindings.empty input) ⟨offset, below⟩).builder
      rest (offset + 1))
    (assignment : Nat → Bool) (environment : Env base (ty :: rest))
    (agree : ∀ position, position < (ty :: rest).length →
      assignment (offset + position) = boundaryTarget (ty :: rest) environment position) :
    Bindings.Agree (tail.bindings.cons (ty := ty) (tail.extension.reference
      (Emitted.coordinate input (Bindings.empty input) ⟨offset, below⟩).root))
      assignment (Valuation.of environment) := by
  intro bound
  cases bound with
  | head =>
      change tail.builder.eval assignment (tail.extension.reference
        (Emitted.coordinate input (Bindings.empty input) ⟨offset, below⟩).root) = _
      rw [Extension.eval_reference, (Emitted.coordinate input (Bindings.empty input)
        ⟨offset, below⟩).correct assignment (fun bound => nomatch bound)
        (fun bound => nomatch bound)]
      have first := agree 0 (by simp)
      rw [Nat.add_zero] at first
      exact first
  | tail bound =>
      apply tail.correct assignment environment.2
      intro position below
      have shifted := agree (position + 1) (by simp only [List.length_cons]; omega)
      rw [show offset + (position + 1) = offset + 1 + position by omega] at shifted
      exact shifted

/-- Emit the boundary inputs from `offset`. -/
@[trust_claim] def boundary {variables : Nat} (input : Builder variables) :
    (context : Ctx) → (offset : Nat) → offset + context.length ≤ variables →
    Boundary input context offset
  | [], _, _ => ⟨input, .refl input, Bindings.empty input, fun _ _ _ bound => nomatch bound⟩
  | _ :: rest, offset, fits =>
      have below : offset < variables := by simp only [List.length_cons] at fits; omega
      let head := Emitted.coordinate input (Bindings.empty input) ⟨offset, below⟩
      let tail := boundary head.builder rest (offset + 1)
        (by simp only [List.length_cons] at fits; omega)
      ⟨tail.builder, head.extension.trans tail.extension,
        tail.bindings.cons (tail.extension.reference head.root),
        boundary_cons_agree input offset below tail⟩

/-- The emitted circuit and its two accepting references. -/
@[trust_claim] structure Accepting (outer : Ctx) (variables : Nat)
    (meaning : Valuation outer → (Nat → Bool) → Bool × Bool) where
  builder : Builder variables
  accept : Bool → Fin builder.operations.size
  correct : ∀ assignment environment,
    (∀ position, position < outer.length →
      assignment position = boundaryTarget outer environment position) →
    ∀ value, builder.eval assignment (accept value) =
      ((meaning (Valuation.of environment) assignment).1 &&
        ((meaning (Valuation.of environment) assignment).2 == value))

/-- Emit a closed fragment's circuit after its boundary inputs. -/
@[trust_claim] def Fragment.accepting {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) :
    Accepting outer (outer.length + fragment.width) (fun valuation assignment =>
      fragment.run outer.length valuation assignment) :=
  let edge := boundary (Builder.empty (outer.length + fragment.width)) outer 0 (by omega)
  let pair := fragment.compileAt edge.builder edge.bindings outer.length (by omega)
  let pairBindings := edge.bindings.extend pair.extension
  let yes := Emitted.and pair.builder pairBindings pair.guard pair.value
  let negated := Emitted.not yes.builder (pairBindings.extend yes.extension)
    (yes.extension.reference pair.value)
  let no := Emitted.and negated.builder
    ((pairBindings.extend yes.extension).extend negated.extension)
    ((yes.extension.trans negated.extension).reference pair.guard) negated.root
  { builder := no.builder
    accept := fun value =>
      cond value (no.extension.reference (negated.extension.reference yes.root)) no.root
    correct := fun assignment environment agree value => by
      have agreeEdge := edge.correct assignment environment
        (fun position below => by rw [Nat.zero_add]; exact agree position below)
      have pairCorrect := pair.correct assignment _ agreeEdge
      have agreePair := agreeEdge.extend pair.extension
      have yesCorrect := yes.correct assignment _ agreePair
      have agreeYes := agreePair.extend yes.extension
      have negatedCorrect := negated.correct assignment _ agreeYes
      have noCorrect := no.correct assignment _ (agreeYes.extend negated.extension)
      simp only [Extension.eval_reference] at negatedCorrect noCorrect
      cases value
      · simp only [Bool.cond_false]
        rw [noCorrect, negatedCorrect, pairCorrect.1, pairCorrect.2]
        cases (fragment.run outer.length (Valuation.of environment) assignment).2 <;> simp
      · simp only [Bool.cond_true]
        rw [Extension.eval_reference, Extension.eval_reference, yesCorrect, pairCorrect.1,
          pairCorrect.2]
        cases (fragment.run outer.length (Valuation.of environment) assignment).2 <;> simp }

/-- A compiled fragment: its circuit, what each circuit input stands for, and
the operation whose count is the mass returning each Boolean. -/
@[trust_claim] structure Compiled (outer : Ctx) where
  circuit : Circuit
  inputs : Array (Input outer)
  accept : Bool → Nat

/-- Compile a fragment closed over `outer`. Compilation is structural, so a
closed program's circuit reduces by `rfl`. -/
@[trust_claim] def Fragment.compile {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) : Compiled outer :=
  let accepting := fragment.accepting
  { circuit := accepting.builder.circuit (accepting.accept true)
    inputs := ((List.range outer.length).map Input.boundary ++
      fragment.inputs (Frame.root outer)).toArray
    accept := fun value => (accepting.accept value).val }

@[trust_claim] theorem Fragment.compile_valid {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) : fragment.compile.circuit.Valid :=
  Builder.circuit_valid _ _

@[trust_claim] theorem Fragment.compile_variables {outer : Ctx} {grade : Grade}
    {source : Code outer grade (ty% 𝔹)} (fragment : Fragment source) :
    fragment.compile.circuit.variables = fragment.compile.inputs.size := by
  simp [Fragment.compile, Builder.circuit, fragment.inputs_length]

@[trust_claim] theorem Fragment.accept_bound {outer : Ctx} {grade : Grade} {source : Code outer grade (ty% 𝔹)}
    (fragment : Fragment source) (value : Bool) :
    fragment.compile.accept value < fragment.compile.circuit.operations.size :=
  (fragment.accepting.accept value).isLt

/-- Where the boundary inputs carry the environment, each accepting operation
is true exactly when every score leaf takes its path condition and the
fragment returns that Boolean. -/
@[trust_claim] theorem Fragment.compile_accept {outer : Ctx} {grade : Grade}
    {source : Code outer grade (ty% 𝔹)} (fragment : Fragment source)
    (assignment : Nat → Bool) (environment : Env base outer)
    (agree : ∀ position, position < outer.length →
      assignment position = boundaryTarget outer environment position)
    (value : Bool) :
    fragment.compile.circuit.evalAt assignment (fragment.compile.accept value) =
      ((fragment.run outer.length (Valuation.of environment) assignment).1 &&
        ((fragment.run outer.length (Valuation.of environment) assignment).2 == value)) := by
  change (fragment.accepting.builder.circuit (fragment.accepting.accept true)).evalAt
    assignment (fragment.accepting.accept value) = _
  rw [Builder.circuit_evalAt _ _ _ _ (fragment.accepting.accept value).isLt]
  exact fragment.accepting.correct assignment environment agree value

end RePPL.Ag.Reflection.Discrete
