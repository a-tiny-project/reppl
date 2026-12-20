module

public import Probability.QuasiBorel.Space

namespace Probability.QuasiBorel

public section

universe u

namespace Space

/-- The quasi-Borel function space `domain → codomain`, allowing probabilistic
programs to sample, return, and pass functions (such as random curves or
stochastic policies) as first-class values.

Its carrier is `Hom domain codomain`, and a random family of functions is
admissible when uncurried evaluation on admissible seed-input pairs is
admissible in `codomain`. -/
@[reducible, expose] def exponential {Ω : Type u} {source : Source Ω}
    (domain codomain : Space source) : Space source where
  Carrier := Hom domain codomain
  Random := fun family =>
    ∀ {randomPair : Ω → (sourceObject source).Carrier × domain.Carrier},
      (product (sourceObject source) domain).Random randomPair →
        codomain.Random fun value => family (randomPair value).1 (randomPair value).2
  constant := by
    intro morphism randomPair randomPairValid
    exact morphism.map_random randomPairValid.2
  reparam := by
    intro reparam family reparamMeasurable familyRandom randomPair randomPairValid
    have transformedPairValid :
        (product (sourceObject source) domain).Random
          (fun value => (reparam (randomPair value).1, (randomPair value).2)) :=
      ⟨source.comp randomPairValid.1 reparamMeasurable, randomPairValid.2⟩
    exact familyRandom transformedPairValid
  piecewise := by
    intro partition branches partitionMeasurable branchesRandom randomPair randomPairValid
    change codomain.Random fun value =>
      branches (partition (randomPair value).1) (randomPair value).1 (randomPair value).2
    exact codomain.piecewise
      (source.partition_reparam partitionMeasurable randomPairValid.1)
      (fun index => branchesRandom index randomPairValid)

/-- Applies a function from the function space `exponential domain codomain` to
an argument in `domain` as a joint quasi-Borel morphism. -/
@[expose] def evaluate {Ω : Type u} {source : Source Ω} (domain codomain : Space source) :
    Hom (product (exponential domain codomain) domain) codomain where
  toFun := fun pair => pair.1.toFun pair.2
  map_random := by
    intro randomPair randomPairValid
    exact randomPairValid.1
      (randomPair := fun value => (value, (randomPair value).2))
      ⟨source.identity, randomPairValid.2⟩

/-- Converts a two-argument morphism `(parameter, domain) → codomain` into a
higher-order morphism returning a function in `exponential domain codomain`. -/
@[expose] def curry {Ω : Type u} {source : Source Ω} {parameter domain codomain : Space source}
    (morphism : Hom (product parameter domain) codomain) :
    Hom parameter (exponential domain codomain) where
  toFun := fun parameterValue => {
    toFun := fun domainValue => morphism.toFun (parameterValue, domainValue)
    map_random := fun domainRandom =>
      morphism.map_random ⟨parameter.constant parameterValue, domainRandom⟩
  }
  map_random := by
    intro parameterRandom parameterRandomValid randomPair randomPairValid
    apply morphism.map_random
    exact ⟨parameter.reparam randomPairValid.1 parameterRandomValid, randomPairValid.2⟩

/-- Converts a function-returning morphism `parameter → (domain → codomain)`
back into a joint morphism taking `(parameter, domain)` together. -/
@[expose] def uncurry {Ω : Type u} {source : Source Ω} {parameter domain codomain : Space source}
    (morphism : Hom parameter (exponential domain codomain)) :
    Hom (product parameter domain) codomain :=
  Hom.comp (evaluate domain codomain)
    (pair (Hom.comp morphism (first parameter domain)) (second parameter domain))

/-- Precompose and postcompose inside an exponential. -/
@[expose] def exponentialMap {Ω : Type u} {source : Source Ω}
    {domain other codomain target : Space source}
    (before : Hom other domain) (after : Hom codomain target) :
    Hom (exponential domain codomain) (exponential other target) :=
  curry (Hom.comp after
    (Hom.comp (evaluate domain codomain) (productMap (Hom.identity _) before)))

@[simp] theorem evaluate_pair {Ω : Type u} {source : Source Ω}
    {domain codomain : Space source} (function : Hom domain codomain)
    (argument : domain.Carrier) :
    evaluate domain codomain (function, argument) = function argument := rfl

@[simp] theorem curry_apply {Ω : Type u} {source : Source Ω}
    {parameter domain codomain : Space source}
    (morphism : Hom (product parameter domain) codomain)
    (parameterValue : parameter.Carrier) (domainValue : domain.Carrier) :
    curry morphism parameterValue domainValue = morphism (parameterValue, domainValue) := rfl

@[simp] theorem uncurry_apply {Ω : Type u} {source : Source Ω}
    {parameter domain codomain : Space source}
    (morphism : Hom parameter (exponential domain codomain))
    (value : (product parameter domain).Carrier) :
    uncurry morphism value = morphism value.1 value.2 := rfl

@[simp] theorem exponentialMap_apply {Ω : Type u} {source : Source Ω}
    {domain other codomain target : Space source}
    (before : Hom other domain) (after : Hom codomain target)
    (morphism : Hom domain codomain) (value : other.Carrier) :
    exponentialMap before after morphism value = after (morphism (before value)) := rfl

theorem uncurry_curry {Ω : Type u} {source : Source Ω}
    {parameter domain codomain : Space source}
    (morphism : Hom (product parameter domain) codomain) :
    uncurry (curry morphism) = morphism := by
  ext value
  rfl

theorem curry_uncurry {Ω : Type u} {source : Source Ω}
    {parameter domain codomain : Space source}
    (morphism : Hom parameter (exponential domain codomain)) :
    curry (uncurry morphism) = morphism := by
  apply Hom.ext
  intro parameterValue
  apply Hom.ext
  intro domainValue
  rfl

end Space

end

end Probability.QuasiBorel
