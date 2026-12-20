module

public import RePPL.Inference.Exact.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Delivery

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

noncomputable def requestAt {context : Ctx} {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) (grade : Grade) (result : Ty) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Request.request (Exact.Law.lawInterfaceAt context grade result)
    fun target delivered => ∀ parameter, delivered (encode parameter) = target (encode parameter)

abbrev At {context : Ctx} {X : Core.Law.QSpace} {result : Ty}
    (encode : Hom X (environment context)) (grade : Grade)
    (target : Core.Law.LawFamily (environment context) (space result)) :=
  Core.Answer (Core.Answer.identitySubject _) (requestAt encode grade result) target

noncomputable def law {context : Ctx} {grade : Grade} {result : Ty}
    (program : Code context grade result) (safe : Safe program Measure.Set.univ) :
    Core.Law.LawFamily (environment context) (space result) :=
  Hom.comp (Laws.embed grade (space result)) (Safe.Meaning.meaning program safe)

@[macro_inline] def selfAt {context : Ctx} {X : Core.Law.QSpace} {grade : Grade} {result : Ty}
    (encode : Hom X (environment context)) (program : Code context grade result)
    (safe : Safe program Measure.Set.univ) : At encode grade (law program safe) where
  exhibit := program
  holds := ⟨_, _, rfl, fun _ => rfl, safe, rfl⟩

@[macro_inline] def ofAnswer {context : Ctx} {X : Core.Law.QSpace}
    {sourceGrade grade : Grade} {result : Ty} {encode : Hom X (environment context)}
    {program : Code context sourceGrade result} (safe : Safe program Measure.Set.univ)
    (answer : Core.Law.LawAnswer
      (requestAt encode grade result) program) : At encode grade (law program safe) :=
  answer.ofDenotation fun _ denotes =>
    (Core.Law.churchLawSubject context sourceGrade result).functional
      (Core.Law.lawDenotation program safe) denotes

@[macro_inline] def toAnswer {context : Ctx} {X : Core.Law.QSpace}
    {sourceGrade grade : Grade} {result : Ty} {encode : Hom X (environment context)}
    {program : Code context sourceGrade result} (safe : Safe program Measure.Set.univ)
    (delivery : At encode grade (law program safe)) :
    Core.Law.LawAnswer
      (requestAt encode grade result) program where
  exhibit := delivery.exhibit
  holds := by
    obtain ⟨target, witness, same, satisfied, realized⟩ := delivery.holds
    change law program safe = target at same
    exact ⟨target, witness, same ▸ Core.Law.lawDenotation program safe, satisfied, realized⟩

@[macro_inline] def restrict {context : Ctx} {X : Core.Law.QSpace} {grade : Grade} {result : Ty}
    {target : Core.Law.LawFamily (environment context) (space result)}
    (delivery : At (Hom.identity _) grade target) (encode : Hom X (environment context)) :
    At encode grade target where
  exhibit := delivery.exhibit
  holds := by
    obtain ⟨meaning, witness, same, satisfied, realized⟩ := delivery.holds
    exact ⟨meaning, witness, same, fun parameter => satisfied (encode parameter), realized⟩

@[macro_inline] def transportAt {context : Ctx} {X : Core.Law.QSpace} {grade : Grade} {result : Ty}
    {encode : Hom X (environment context)}
    {target other : Core.Law.LawFamily (environment context) (space result)}
    (delivery : At encode grade target)
    (same : ∀ parameter, target (encode parameter) = other (encode parameter)) :
    At encode grade other where
  exhibit := delivery.exhibit
  holds := by
    obtain ⟨meaning, witness, equal, satisfied, realized⟩ := delivery.holds
    cases equal
    exact ⟨other, witness, rfl, fun parameter => (satisfied parameter).trans (same parameter), realized⟩

@[macro_inline] def ofLawRefines {context : Ctx} {X : Core.Law.QSpace}
    {grade sourceGrade : Grade} {result : Ty} {encode : Hom X (environment context)}
    {program rewritten : Code context sourceGrade result}
    (refines : Rewrite.LawRefines program rewritten)
    (safe : Safe program Measure.Set.univ)
    (delivery : At encode grade (law rewritten (refines.meaning safe).choose)) :
    At encode grade (law program safe) := by
  apply transportAt delivery
  intro parameter
  have same := congrArg (Hom.comp (Laws.embed sourceGrade (space result)))
    (refines.meaning safe).choose_spec
  exact congrArg (fun family : Core.Law.LawFamily (environment context) (space result) =>
    family (encode parameter)) same

end RePPL.Inference.Exact.Delivery
