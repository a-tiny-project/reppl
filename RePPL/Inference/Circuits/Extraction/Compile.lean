module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Circuits.Extraction.Fragment
public import RePPL.Inference.Circuits.Extraction.Builder
import RePPL.Ch.Syntax.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Extraction.Compile

open Probability.Inference.KnowledgeCompilation
open Probability.Discrete
open RePPL.Ch RePPL.Ch.Syntax.Core
open Carrier.Base (base)

/-- A source Boolean variable refers to one earlier emitted operation. -/
abbrev Bindings {variables : Nat} (builder : Builder variables) (context : Ctx) :=
  Var context .bool → Fin builder.operations.size

def Bindings.empty {variables : Nat} (builder : Builder variables) : Bindings builder [] :=
  fun boundVar => nomatch boundVar

def Bindings.extend {variables : Nat} {earlier later : Builder variables} {context : Ctx}
    (bindings : Bindings earlier context) (extension : Builder.Extension earlier later) :
    Bindings later context :=
  fun boundVar => extension.reference (bindings boundVar)

def Bindings.bool {variables : Nat} {builder : Builder variables} {context : Ctx}
    (bindings : Bindings builder context) (reference : Fin builder.operations.size) :
    Bindings builder (.bool :: context)
  | .head => reference
  | .tail boundVar => bindings boundVar

def Bindings.unit {variables : Nat} {builder : Builder variables} {context : Ctx}
    (bindings : Bindings builder context) : Bindings builder (.unit :: context)
  | .tail boundVar => bindings boundVar

/-- The environment and circuit references agree on every available Boolean. -/
def Bindings.Agree {variables : Nat} {builder : Builder variables} {context : Ctx}
    (bindings : Bindings builder context) (assignment : Nat → Bool)
    (environment : Env base context) : Prop :=
  ∀ boundVar, builder.eval assignment (bindings boundVar) = boundVar.get base environment

theorem Bindings.Agree.extend {variables : Nat} {earlier later : Builder variables} {context : Ctx}
    {bindings : Bindings earlier context} {assignment : Nat → Bool} {environment : Env base context}
    (agree : bindings.Agree assignment environment) (extension : Builder.Extension earlier later) :
    (bindings.extend extension).Agree assignment environment := by
  intro boundVar
  exact (extension.eval assignment (bindings boundVar)).trans (agree boundVar)

theorem Bindings.Agree.bool {variables : Nat} {builder : Builder variables} {context : Ctx}
    {bindings : Bindings builder context} {assignment : Nat → Bool} {environment : Env base context}
    (agree : bindings.Agree assignment environment) (reference : Fin builder.operations.size)
    (value : Bool) (correct : builder.eval assignment reference = value) :
    (bindings.bool reference).Agree assignment (value, environment) := by
  intro boundVar
  cases boundVar with
  | head => exact correct
  | tail boundVar => exact agree boundVar

theorem Bindings.Agree.unit {variables : Nat} {builder : Builder variables} {context : Ctx}
    {bindings : Bindings builder context} {assignment : Nat → Bool} {environment : Env base context}
    (agree : bindings.Agree assignment environment) :
    bindings.unit.Agree assignment ((), environment) := by
  intro boundVar
  cases boundVar with
  | tail boundVar => exact agree boundVar

/-- Compilation carries a proof about the source meaning, without changing the source index. -/
structure Compiled {variables : Nat} (input : Builder variables) {context : Ctx}
    (bindings : Bindings input context) (meaning : Env base context → (Nat → Bool) → Bool) where
  builder : Builder variables
  extension : Builder.Extension input builder
  root : Fin builder.operations.size
  correct : ∀ assignment environment, bindings.Agree assignment environment →
    builder.eval assignment root = meaning environment assignment

/-- Compile Boolean syntax directly into shared circuit references. -/
def _root_.RePPL.Inference.Circuits.Extraction.Fragment.Boolean.compile {context : Ctx}
    {value : context ⊢ 𝔹} (expression : Fragment.Boolean value) {variables : Nat}
    (builder : Builder variables) (bindings : Bindings builder context) :
    Compiled builder bindings (fun environment _ => value.eval base expression.pure environment) :=
  match expression with
  | .var boundVar =>
      ⟨builder, .refl builder, bindings boundVar,
        fun assignment environment agree => (agree boundVar).trans (by simp only [phrase_eval])⟩
  | .literal false =>
      ⟨builder.push .falsity trivial, builder.extension_push .falsity trivial,
        builder.last .falsity trivial,
        fun assignment _ _ =>
          (builder.push_false assignment).trans (by simp only [phrase_eval, LiteralForm.denote])⟩
  | .literal true =>
      ⟨builder.push .truth trivial, builder.extension_push .truth trivial,
        builder.last .truth trivial,
        fun assignment _ _ =>
          (builder.push_true assignment).trans (by simp only [phrase_eval, LiteralForm.denote])⟩
  | .ite (condition := sourceCondition) condition left right => by
      let c := condition.compile builder bindings
      let l := left.compile c.builder (bindings.extend c.extension)
      let r := right.compile l.builder (bindings.extend (c.extension.trans l.extension))
      let ce := l.extension.trans r.extension
      let cr := ce.reference c.root
      let lr := r.extension.reference l.root
      let op := Operation.ite cr lr r.root
      have valid : op.Valid variables r.builder.operations.size := ⟨cr.isLt, lr.isLt, r.root.isLt⟩
      refine ⟨r.builder.push op valid,
        c.extension.trans
          (l.extension.trans (r.extension.trans (r.builder.extension_push op valid))),
        r.builder.last op valid, ?_⟩
      intro assignment environment agree
      have hc := c.correct assignment environment agree
      have hl := l.correct assignment environment (agree.extend c.extension)
      have hr := r.correct assignment environment (agree.extend (c.extension.trans l.extension))
      change (r.builder.push (.ite cr lr r.root) _).eval assignment r.builder.operations.size = _
      rw [Builder.push_ite]
      change (if r.builder.eval assignment c.root then r.builder.eval assignment l.root
        else r.builder.eval assignment r.root) = _
      rw [ce.eval assignment c.root, r.extension.eval assignment l.root, hc, hl, hr]
      cases selected : sourceCondition.eval base condition.pure environment <;>
        simp [phrase_eval, selected] <;>
        rfl

/-- Draws allocate coordinates; deterministic bindings reuse the compiled reference. -/
def _root_.RePPL.Inference.Circuits.Extraction.Fragment.Program.compile {context : Ctx}
    {source : context ⊢ Prob 𝔹} (program : Fragment.Program source) {variables : Nat}
    (builder : Builder variables) (bindings : Bindings builder context) (offset : Nat)
    (fits : offset + program.variables ≤ variables) :
    Compiled builder bindings
      (fun environment assignment => program.run offset environment assignment) :=
  match program with
  | .ret value => value.compile builder bindings
  | .threshold literal => by
      have bound : offset < variables := by
        simp only [Fragment.Program.variables, Fragment.Program.parameters, List.length_cons,
          List.length_nil] at fits
        omega
      let key : Fin variables := ⟨offset, bound⟩
      exact ⟨builder.push (.variable key) key.isLt, builder.extension_push (.variable key) key.isLt,
        builder.last (.variable key) key.isLt,
        fun assignment _ _ => builder.push_variable key assignment⟩
  | .sample literal body => by
      have bound : offset < variables := by
        simp only [Fragment.Program.variables, Fragment.Program.parameters,
          List.length_cons] at fits
        omega
      have remaining : offset + 1 + body.variables ≤ variables := by
        simpa only [Fragment.Program.variables, Fragment.Program.parameters, List.length_cons,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using fits
      let key : Fin variables := ⟨offset, bound⟩
      let next := builder.push (.variable key) key.isLt
      let extension := builder.extension_push (.variable key) key.isLt
      let reference := builder.last (.variable key) key.isLt
      let compiled :=
        body.compile next ((bindings.extend extension).bool reference) (offset + 1) remaining
      refine ⟨compiled.builder, extension.trans compiled.extension, compiled.root, ?_⟩
      intro assignment environment agree
      exact compiled.correct assignment (assignment offset, environment)
        ((agree.extend extension).bool reference (assignment offset)
          (builder.push_variable key assignment))
  | .letBool (value := value) expression body => by
      let first := expression.compile builder bindings
      let compiled :=
        body.compile first.builder ((bindings.extend first.extension).bool first.root) offset fits
      refine ⟨compiled.builder, first.extension.trans compiled.extension, compiled.root, ?_⟩
      intro assignment environment agree
      exact compiled.correct assignment (value.eval base expression.pure environment, environment)
        ((agree.extend first.extension).bool first.root
          (value.eval base expression.pure environment)
          (first.correct assignment environment agree))
  | .branch (condition := sourceCondition) condition left right => by
      let c := condition.compile builder bindings
      let l := left.compile c.builder (bindings.extend c.extension).unit
      let r := right.compile l.builder (bindings.extend (c.extension.trans l.extension)).unit
      let ce := l.extension.trans r.extension
      let cr := ce.reference c.root
      let lr := r.extension.reference l.root
      let op := Operation.ite cr lr r.root
      have valid : op.Valid variables r.builder.operations.size := ⟨cr.isLt, lr.isLt, r.root.isLt⟩
      refine ⟨r.builder.push op valid,
        c.extension.trans
          (l.extension.trans (r.extension.trans (r.builder.extension_push op valid))),
        r.builder.last op valid, ?_⟩
      intro assignment environment agree
      have hc := c.correct assignment environment agree
      have hl := l.correct assignment ((), environment) (agree.extend c.extension).unit
      have hr :=
        r.correct assignment ((), environment) (agree.extend (c.extension.trans l.extension)).unit
      change (r.builder.push (.ite cr lr r.root) _).eval assignment r.builder.operations.size = _
      rw [Builder.push_ite]
      change (if r.builder.eval assignment c.root then r.builder.eval assignment l.root
        else r.builder.eval assignment r.root) = _
      rw [ce.eval assignment c.root, r.extension.eval assignment l.root, hc, hl, hr]
      cases selected : sourceCondition.eval base condition.pure environment <;>
        simp [Fragment.Program.run, selected] <;>
        rfl

end RePPL.Inference.Circuits.Extraction.Compile
