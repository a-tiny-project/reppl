module

public import RePPL.Inference.Exact.Inner.Runtime

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Inner.Client

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Measurable.Substitution Ch.Meaning.Safe.FirstOrder Ch.Meaning Exact.Enumerate Exact.Enumerate.Walk Exact.Enumerate.ListOps Exact.Inner.Runtime Probability.Measure Probability.Real

structure RuntimeSource {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Code context grade ty) where
  carrier : Carrier
  code : Val context (Accum carrier ty)
  emits : Emits carrier source code

namespace RuntimeSource

variable {context target : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}

def ofEmission (ops : Carrier)
    (emission : {code : Val context (Accum ops ty) // Emits ops source code}) :
    RuntimeSource source :=
  ⟨ops, emission.val, emission.property⟩

theorem ofNormalized_emits (receipt : RuntimeSource source)
    (code : Val context (Accum receipt.carrier ty))
    (same : receipt.code = code) : Emits receipt.carrier source code :=
  same ▸ receipt.emits

def ofNormalized (receipt : RuntimeSource source)
    (code : Val context (Accum receipt.carrier ty))
    (same : receipt.code = code) : RuntimeSource source :=
  ⟨receipt.carrier, code, ofNormalized_emits receipt code same⟩

theorem reading (receipt : RuntimeSource source) (environment : FirstOrderContext context)
    (result : FirstOrder ty) : FirstOrderInterpretation environment result source :=
  Classical.choose (receipt.emits.sound environment result)

def probability (receipt : RuntimeSource source) (space : Discrete ty)
    (substitution : Substitution context target) (point : Val target ty) :
    Val target (.real .nonneg) :=
  discretePointCode receipt.carrier space (receipt.code.subst substitution) point

def total (receipt : RuntimeSource source) (substitution : Substitution context target) :
    Val target (.real .nonneg) :=
  totalCode receipt.carrier (receipt.code.subst substitution)

theorem instantiated (receipt : RuntimeSource source) (environment : FirstOrderContext context)
    (substitution : Substitution context target)
    (pure : ∀ {bound : Ty} (boundVar : Var context bound), Core.Pure (substitution boundVar)) :
    Emits receipt.carrier (source.subst substitution) (receipt.code.subst substitution) := by
  have substituted : Core.Pure (receipt.code.subst substitution) :=
    Phrase.admitted_subst receipt.code (fun boundVar _ => pure boundVar) receipt.emits.pure
  refine ⟨substituted, fun targetEnvironment result => ?_⟩
  obtain ⟨meaning, law⟩ := receipt.emits.sound environment result
  have images : ∀ {bound : Ty} (boundVar : Var context bound),
      Safe (substitution boundVar) Set.univ := fun boundVar => Safe.of_pure (pure boundVar) _
  refine ⟨meaning.subst targetEnvironment substitution images, fun input => ?_⟩
  rw [eval_subst_pure receipt.emits.pure substitution pure substituted,
    FirstOrderInterpretation.kernel_subst_apply _ meaning pure images]
  exact law _

theorem probability_pure (receipt : RuntimeSource source) (space : Discrete ty)
    (substitution : Substitution context target)
    (pure : ∀ {bound : Ty} (boundVar : Var context bound), Core.Pure (substitution boundVar))
    (point : Val target ty) (pointPure : Core.Pure point) :
    Core.Pure (receipt.probability space substitution point) :=
  discretePointCode_pure receipt.carrier space
    (Phrase.admitted_subst receipt.code (fun boundVar _ => pure boundVar) receipt.emits.pure)
    pointPure

theorem probability_correct (receipt : RuntimeSource source) (space : Discrete ty)
    (environment : FirstOrderContext context) (targetEnvironment : FirstOrderContext target)
    (substitution : Substitution context target)
    (pure : ∀ {bound : Ty} (boundVar : Var context bound), Core.Pure (substitution boundVar))
    (point : Val target ty) (pointPure : Core.Pure point) :
    ∃ meaning : FirstOrderInterpretation targetEnvironment space.firstOrder (source.subst substitution),
      ∀ input,
        ENNReal.finite ((receipt.probability space substitution point).eval base
            (discretePointCode_pure receipt.carrier space
              (receipt.instantiated environment substitution pure).pure pointPure)
            input) = meaning.kernel input (Set.singleton (point.eval base pointPure input)) :=
  discretePointCode_correct receipt.carrier space
    (receipt.instantiated environment substitution pure) targetEnvironment pointPure

theorem probability_eval (receipt : RuntimeSource source) (space : Discrete ty)
    (environment : FirstOrderContext context) (targetEnvironment : FirstOrderContext target)
    (substitution : Substitution context target)
    (pure : ∀ {bound : Ty} (boundVar : Var context bound), Core.Pure (substitution boundVar))
    (point : Val target ty) (pointPure : Core.Pure point)
    (reading : FirstOrderInterpretation environment space.firstOrder source)
    (mass : Env base context → ty.denote base → NNReal)
    (law : ∀ input value,
      reading.kernel input (Set.singleton value) = ENNReal.finite (mass input value))
    (input : Env base target) :
    (receipt.probability space substitution point).eval base
        (discretePointCode_pure receipt.carrier space
          (receipt.instantiated environment substitution pure).pure pointPure)
        input =
      mass (Substitution.eval base substitution pure input) (point.eval base pointPure input) := by
  obtain ⟨meaning, queryLaw⟩ := receipt.probability_correct space environment targetEnvironment
    substitution pure point pointPure
  have images : ∀ {bound : Ty} (boundVar : Var context bound),
      Safe (substitution boundVar) Set.univ := fun boundVar => Safe.of_pure (pure boundVar) _
  have substituted := FirstOrderInterpretation.kernel_subst_apply meaning reading pure images input
  apply ENNReal.finite_injective
  rw [queryLaw input, substituted]
  exact law _ _

theorem total_correct (receipt : RuntimeSource source) (environment : FirstOrderContext context)
    (targetEnvironment : FirstOrderContext target) (result : FirstOrder ty)
    (substitution : Substitution context target)
    (pure : ∀ {bound : Ty} (boundVar : Var context bound), Core.Pure (substitution boundVar)) :
    ∃ meaning : FirstOrderInterpretation targetEnvironment result (source.subst substitution),
      ∀ input,
        ENNReal.finite ((receipt.total substitution).eval base
            (totalCode_pure receipt.carrier result.total
              (receipt.instantiated environment substitution pure).pure)
            input) = meaning.kernel input Set.univ :=
  totalCode_correct receipt.carrier (receipt.instantiated environment substitution pure)
    targetEnvironment result

end RuntimeSource

end RePPL.Inference.Exact.Inner.Client
