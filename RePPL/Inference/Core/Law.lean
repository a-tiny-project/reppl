module

public import RePPL.Inference.Core.Agreement
public import RePPL.Inference.Core.Answer.Denotation
public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Reads
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Law

open Probability Probability.QuasiBorel

/-- Quasi-Borel spaces over the real random source. -/
abbrev QSpace := QuasiBorel.Space SFinite.realSource

/-- A parameterized law retains joint quasi-Borel measurability.

`X` is the space of inputs and `Y` the space of results. A value of this type
is a quasi-Borel morphism (`Hom`) assigning an s-finite law on `Y` to each
input in `X`. An s-finite law is a countable sum of finite laws, so its total
mass may be zero or infinite and need not be one. The morphism requirement
retains measurable dependence on the input. -/
abbrev LawFamily (X Y : QSpace) := Hom X (SFinite.object Y)

/-- The law meaning of a Church source, read at the common s-finite grade.
The source retains its grade and has a denotation only where it is safe on
every environment: its global meaning there. An encoded family asks about
precomposition by pulling its request back.

`Γ` lists the types of free variables, `g` is the program's effect grade, and
`τ` is its result type. The subject's sources are typed programs `Code Γ g τ`.
Its targets are `LawFamily` values from environments for `Γ` to s-finite laws
on the quasi-Borel interpretation of `τ`. Denotation requires a `Safe` proof
on all environments and equality with the resulting semantic meaning after
`Laws.embed` includes the grade-specific law in the s-finite space. This
subject does not interpret a native executable. -/
@[implicit_reducible, trust_claim] noncomputable def churchLawSubject (Γ : Ch.Syntax.Core.Ctx)
    (g : Ch.Syntax.Type.Grade) (τ : Ch.Syntax.Type.Ty) :
    Answer.Subject
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ)) where
  Source := Ch.Syntax.Core.Code Γ g τ
  denotes program law :=
    ∃ safe : Ch.Meaning.Safe program Measure.Set.univ,
      law =
        Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ))
          (Ch.Meaning.Safe.Meaning.meaning program safe)
  functional := fun ⟨_, left⟩ ⟨_, right⟩ => left.trans right.symm

/-- An answer to `request` about the Church program `program`, read at its law
(`churchLawSubject`). It is `Answer (churchLawSubject Γ g τ) request program`
with the program explicit and its context, grade and result implicit, so a
rule's conclusion is matched against a goal by its request and its program
before the grade: a rule at `Code.bind first next`, whose grade is
`Grade.join` of its parts' grades, reads the parts from the goal's program and
then checks the join. Every request's law answer is this form, and its public
names (`Requests.Parameters.WeightedAnswer` and the rest) are its views. -/
abbrev LawAnswer {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    (request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ)))
    (program : Ch.Syntax.Core.Code Γ g τ) :=
  Answer (churchLawSubject Γ g τ) request program

/-- A typed Church program denotes `μ` under `churchLawSubject` exactly when
it is safe in every input environment and `μ` equals its semantic meaning
embedded into s-finite laws. `Γ` is the free-variable context, `g` the effect
grade, and `τ` the result type. `Safe p Set.univ` supplies the semantic
preconditions everywhere, and `meaning p safe` is the resulting quasi-Borel
morphism. `Laws.embed` expresses its grade-specific law at the common s-finite
grade. The equivalence unfolds the subject's definition and introduces no
additional existence or native-execution claim. -/
@[trust_claim] theorem sem_churchLaw_iff {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade}
    {τ : Ch.Syntax.Type.Ty} (p : Ch.Syntax.Core.Code Γ g τ)
    (μ : LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ)) :
    Answer.Sem (churchLawSubject Γ g τ) p μ ↔
      ∃ safe : Ch.Meaning.Safe p Measure.Set.univ,
        μ =
          Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ))
            (Ch.Meaning.Safe.Meaning.meaning p safe) :=
  Iff.rfl

/-- A program safe everywhere denotes its law. -/
@[trust_claim] theorem denotes_of_safe {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade}
    {τ : Ch.Syntax.Type.Ty} (p : Ch.Syntax.Core.Code Γ g τ)
    (safe : Ch.Meaning.Safe p Measure.Set.univ) : Agreement.Denotes (churchLawSubject Γ g τ) p :=
  ⟨_, (sem_churchLaw_iff p _).mpr ⟨safe, rfl⟩⟩

/-- A program safe on every environment denotes its global meaning under the
law subject. -/
@[trust_claim] theorem lawDenotation {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade}
    {τ : Ch.Syntax.Type.Ty} (p : Ch.Syntax.Core.Code Γ g τ)
    (safe : Ch.Meaning.Safe p Measure.Set.univ) :
    Answer.Sem (churchLawSubject Γ g τ) p
      (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ))
        (Ch.Meaning.Safe.Meaning.meaning p safe)) :=
  ⟨safe, rfl⟩

/-- A program read everywhere denotes its reading's law under the law subject.
A reading composed from the construct rules is handed to a request here. -/
@[trust_claim] theorem lawDenotation_of_reads {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade}
    {τ : Ch.Syntax.Type.Ty} {p : Ch.Syntax.Core.Code Γ g τ}
    {reading : Hom (Ch.Meaning.Safe.Region.space (Measure.Set.univ : Ch.Meaning.Safe.Region Γ))
      (Ch.Meaning.Space.Monad.laws g (Ch.Meaning.Space.Types.space τ))}
    (reads : Ch.Meaning.Reads p Measure.Set.univ reading) :
    Answer.Sem (churchLawSubject Γ g τ) p
      (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ))
        (Hom.comp reading (Ch.Meaning.Safe.Region.everywhere Γ))) :=
  ⟨reads.safe, congrArg (Hom.comp _) (Hom.ext fun point => (reads.meaning reads.safe point).symm)⟩

/-- Lifting a probability program keeps its law: the lifted program denotes
the law its body denotes. -/
@[trust_claim] theorem lawDenotation_lift {Γ : Ch.Syntax.Core.Ctx} {τ : Ch.Syntax.Type.Ty}
    {p : Ch.Syntax.Core.Code Γ .prob τ}
    {law : LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ)}
    (denotes : Answer.Sem (churchLawSubject Γ .prob τ) p law) :
    Answer.Sem (churchLawSubject Γ .sfin τ) (Ch.Syntax.Core.Phrase.lift p) law := by
  obtain ⟨safe, rfl⟩ := denotes
  refine ⟨Ch.Meaning.Safe.lift safe, Hom.ext fun input => ?_⟩
  change Ch.Meaning.Space.Monad.Laws.embed .prob _ (Ch.Meaning.Safe.Meaning.meaning p safe input) =
    Ch.Meaning.Space.Monad.Laws.embed .sfin _
      (Ch.Meaning.Safe.Meaning.meaning (Ch.Syntax.Core.Phrase.lift p) (Ch.Meaning.Safe.lift safe) input)
  refine (congrArg (Ch.Meaning.Space.Monad.Laws.embed .prob _)
      (Ch.Meaning.Safe.Meaning.meaning_apply p safe input)).trans
    (Eq.trans ?_
      (congrArg (Ch.Meaning.Space.Monad.Laws.embed .sfin _)
        ((Ch.Meaning.Safe.Meaning.meaning_apply _ _ input).trans
          (Ch.Meaning.Safe.lift_apply p _ _))).symm)
  rfl

@[trust_claim] theorem lawDenotation_promote {Γ : Ch.Syntax.Core.Ctx} {τ : Ch.Syntax.Type.Ty}
    {p : Ch.Syntax.Core.Code Γ .sfin τ}
    {law : LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ)}
    (safe : Ch.Meaning.Safe (Ch.Syntax.Core.Phrase.promote p) Measure.Set.univ)
    (denotes : Answer.Sem (churchLawSubject Γ .sfin τ) p law) :
    Answer.Sem (churchLawSubject Γ .prob τ) (Ch.Syntax.Core.Phrase.promote p) law := by
  obtain ⟨bodySafe, rfl⟩ := denotes
  refine ⟨safe, Hom.ext fun input => ?_⟩
  change Ch.Meaning.Safe.Meaning.meaning p bodySafe input =
    SFinite.ofProbability
      (Ch.Meaning.Safe.Meaning.meaning (Ch.Syntax.Core.Phrase.promote p) safe input)
  exact (Ch.Meaning.Safe.Promote.promote_apply p safe bodySafe input).symm

@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.lift
    {Γ : Ch.Syntax.Core.Ctx} {τ : Ch.Syntax.Type.Ty}
    {request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {p : Ch.Syntax.Core.Code Γ .prob τ}
    (answer : Answer (churchLawSubject Γ .prob τ) request p) :
    Answer (churchLawSubject Γ .sfin τ) request (Ch.Syntax.Core.Phrase.lift p) :=
  answer.ofDenotation fun _ denotes => lawDenotation_lift denotes

@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.promote
    {Γ : Ch.Syntax.Core.Ctx} {τ : Ch.Syntax.Type.Ty}
    {request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {p : Ch.Syntax.Core.Code Γ .sfin τ}
    (answer : Answer (churchLawSubject Γ .sfin τ) request p)
    (safe : Ch.Meaning.Safe (Ch.Syntax.Core.Phrase.promote p) Measure.Set.univ) :
    Answer (churchLawSubject Γ .prob τ) request (Ch.Syntax.Core.Phrase.promote p) :=
  answer.ofDenotation fun _ denotes => lawDenotation_promote safe denotes

/-- A law rewrite keeps a denotation: when the rewrite denotes a law and the
program is safe everywhere, the program denotes that law. The converse fails,
since a rewrite may be safe where its program is not. -/
@[trust_claim] theorem sem_churchLaw_of_lawRefines {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty} {p q : Ch.Syntax.Core.Code Γ g τ}
    (refines : Ch.Meaning.Rewrite.LawRefines p q) (safe : Ch.Meaning.Safe p Measure.Set.univ)
    {law : LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ)}
    (denotes : Answer.Sem (churchLawSubject Γ g τ) q law) :
    Answer.Sem (churchLawSubject Γ g τ) p law := by
  obtain ⟨_, same⟩ := refines.meaning safe
  obtain ⟨_, rfl⟩ := denotes
  exact ⟨safe, congrArg (Hom.comp _) same⟩

/-- An answer about a law rewrite answers the same request about its program,
with the rewrite's exhibit. The target is the program's law, so every anchor
names the program's denotation.

This carries a request across a whole-program translation. The rewrite and its
program share one context, grade and result type, so the scope is a closed
program translated at its own result type. A translation that changes types
inside the program, such as store passing or defunctionalization, proves that
by its own relation. A result that exposes a changed type, such as a memo table
or a closure over one, has no rewrite here to carry it, and separately compiled
components, reused across requests or modules, are out of scope. -/
@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.ofLawRefines {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    {request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {p q : Ch.Syntax.Core.Code Γ g τ} (refines : Ch.Meaning.Rewrite.LawRefines p q)
    (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (answer : Answer (churchLawSubject Γ g τ) request q) :
    Answer (churchLawSubject Γ g τ) request p :=
  answer.ofDenotation fun _ => sem_churchLaw_of_lawRefines refines safe

@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.refineProgram {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    {p q : Ch.Syntax.Core.Code Γ g τ} (refines : Ch.Meaning.Rewrite.LawRefines p q)
    {request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    (answer : LawAnswer request p) : LawAnswer request q :=
  answer.ofDenotation fun _ denotes => by
    obtain ⟨safe, rfl⟩ := denotes
    obtain ⟨rewrittenSafe, same⟩ := refines.meaning safe
    exact ⟨rewrittenSafe, congrArg (Hom.comp _) same.symm⟩

/-- The moved answer has the rewrite's target, which is the program's law. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.ofLawRefines_target {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    {request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {p q : Ch.Syntax.Core.Code Γ g τ} (refines : Ch.Meaning.Rewrite.LawRefines p q)
    (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (answer : Answer (churchLawSubject Γ g τ) request q) :
    (Answer.ofLawRefines refines safe answer).target = answer.target :=
  (Answer.ofLawRefines refines safe answer).target_of
    (sem_churchLaw_of_lawRefines refines safe answer.denotation)

@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.ofLawJoins {Γ : Ch.Syntax.Core.Ctx}
    {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    {request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {p q : Ch.Syntax.Core.Code Γ g τ} (joins : Ch.Meaning.Rewrite.LawJoins p q)
    (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (answer : Answer (churchLawSubject Γ g τ) request q) :
    Answer (churchLawSubject Γ g τ) request p :=
  answer.ofDenotation fun law denotes => by
    obtain ⟨otherSafe, same⟩ := denotes
    refine ⟨safe, same.trans ?_⟩
    exact congrArg (Hom.comp _) (joins.meaning_eq safe otherSafe)

@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.ofLawJoins_exhibit
    {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
    {request : Request
      (LawFamily (Ch.Meaning.Space.Types.environment Γ) (Ch.Meaning.Space.Types.space τ))}
    {p q : Ch.Syntax.Core.Code Γ g τ} (joins : Ch.Meaning.Rewrite.LawJoins p q)
    (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (answer : Answer (churchLawSubject Γ g τ) request q) :
    (answer.ofLawJoins joins safe).exhibit = answer.exhibit := rfl

end RePPL.Inference.Core.Law
