module

public import RePPL.Ch.Meaning.Memo.Translate
public import RePPL.Ch.Syntax.Type.Effect

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate

open Syntax.Core Syntax.Type Syntax.Binding

@[implicit_reducible] def PassedContext (store : Ty) : Effect → Ctx → Ctx
  | .pure, context => context
  | .reads, context => store :: context

@[implicit_reducible] def PassedResult (store : Ty) : Effect → Ty → Ty
  | .pure, ty => ty
  | .reads, ty => .product ty store

@[implicit_reducible] def Evaluation (store : Ty) : Effect → Ctx → Ty → Type
  | .pure, context, ty => Val context ty
  | .reads, context, ty => Code (store :: context) .prob (.product ty store)

namespace Evaluation

variable {store : Ty} {context : Ctx} {bound ty : Ty}

def plug (value : Val context bound) :
    Substitution (store :: bound :: context) (store :: context)
  | _, .head => .var .head
  | _, .tail .head => value.weaken store
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

def rename (effect : Effect) (value : Evaluation store effect context ty)
    {target : Ctx} (reading : Renaming context target) : Evaluation store effect target ty :=
  match effect with
  | .pure => Phrase.rename value reading
  | .reads => Phrase.rename value (Renaming.lift reading)

def weaken (effect : Effect) (value : Evaluation store effect context ty) (extra : Ty) :
    Evaluation store effect (extra :: context) ty :=
  rename effect value (Renaming.weaken extra)

def bind : (left right : Effect) → Evaluation store left context bound →
    Evaluation store right (bound :: context) ty →
    Evaluation store (left.join right) context ty
  | .pure, .pure, first, rest => rest.instantiate first
  | .pure, .reads, first, rest => rest.subst (plug first)
  | .reads, .pure, first, rest =>
      Phrase.bind first (.ret (.pair ((Phrase.weaken store rest).subst unpair)
        (.projectSecond (.var .head))))
  | .reads, .reads, first, rest => seq first rest

def map : (effect : Effect) → Evaluation store effect context bound →
    Val (bound :: context) ty → Evaluation store effect context ty
  | .pure, value, body => bind .pure .pure value body
  | .reads, value, body => bind .reads .pure value body

def map2 {leftTy rightTy : Ty} (left right : Effect)
    (first : Evaluation store left context leftTy)
    (second : Evaluation store right context rightTy)
    (body : Val (rightTy :: leftTy :: context) ty) :
    Evaluation store (left.join right) context ty :=
  bind left right first (map right (weaken right second leftTy) body)

def pair {leftTy rightTy : Ty} (left right : Effect)
    (first : Evaluation store left context leftTy)
    (second : Evaluation store right context rightTy) :
    Evaluation store (left.join right) context (.product leftTy rightTy) :=
  map2 left right first second (.pair (.var (.tail .head)) (.var .head))

def returned : (effect : Effect) → Evaluation store effect context ty →
    Code (PassedContext store effect context) .prob (PassedResult store effect ty)
  | .pure, value => .ret value
  | .reads, code => code

def raise (value : Val context ty) : Evaluation store .reads context ty :=
  .ret (.pair (Phrase.weaken store value) (.var .head))

@[implicit_reducible] def Arrow (store : Ty) : Effect → Ty → Ty → Ty
  | .pure, argument, answer => .arrow argument answer
  | .reads, argument, answer =>
      .arrow (.product argument store) (.thunk .prob (.product answer store))

def argumentStore :
    Substitution (store :: bound :: context) (.product bound store :: context)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

def lambda : (effect : Effect) → Evaluation store effect (bound :: context) ty →
    Val context (Arrow store effect bound ty)
  | .pure, body => .lam body
  | .reads, body => .lam (.thunk (body.subst argumentStore))

def call : (effect : Effect) → Val context (Arrow store effect bound ty) →
    Val context bound → Evaluation store effect context ty
  | .pure, function, argument => .app function argument
  | .reads, function, argument =>
      .force (.app (Phrase.weaken store function)
        (.pair (Phrase.weaken store argument) (.var .head)))

def app (functionEffect argumentEffect callEffect : Effect)
    (function : Evaluation store functionEffect context (Arrow store callEffect bound ty))
    (argument : Evaluation store argumentEffect context bound) :
    Evaluation store (functionEffect.join (argumentEffect.join callEffect)) context ty :=
  bind functionEffect (argumentEffect.join callEffect) function
    (bind argumentEffect callEffect (weaken argumentEffect argument (Arrow store callEffect bound ty))
      (call callEffect (.var (.tail .head)) (.var .head)))

def bindCode : (left right : Effect) → {grade : Grade} →
    Evaluation store left context bound →
    Code (PassedContext store right (bound :: context)) grade (PassedResult store right ty) →
    Code (PassedContext store (left.join right) context) grade
      (PassedResult store (left.join right) ty)
  | .pure, .pure, _, first, rest => rest.instantiate first
  | .pure, .reads, _, first, rest => rest.subst (plug first)
  | .reads, .pure, _, first, rest => seq first (keep rest)
  | .reads, .reads, _, first, rest => seq first rest

@[implicit_reducible] def Thunk (store : Ty) : Effect → Grade → Ty → Ty
  | .pure, grade, answer => .thunk grade answer
  | .reads, grade, answer => .arrow store (.thunk grade (.product answer store))

def thunk : (effect : Effect) → {grade : Grade} →
    Code (PassedContext store effect context) grade (PassedResult store effect ty) →
    Val context (Thunk store effect grade ty)
  | .pure, _, body => .thunk body
  | .reads, _, body => .lam (.thunk body)

def forceAt : (effect : Effect) → {grade : Grade} →
    Val context (Thunk store effect grade ty) →
    Code (PassedContext store effect context) grade (PassedResult store effect ty)
  | .pure, _, value => .force value
  | .reads, _, value => .force (.app (Phrase.weaken store value) (.var .head))

def force (valueEffect forceEffect : Effect) {grade : Grade}
    (value : Evaluation store valueEffect context (Thunk store forceEffect grade ty)) :
    Code (PassedContext store (valueEffect.join forceEffect) context) grade
      (PassedResult store (valueEffect.join forceEffect) ty) :=
  bindCode valueEffect forceEffect value (forceAt forceEffect (.var .head))



theorem passing_pair {left right left' right' : Ty}
    (first : Latent Effect left) (second : Latent Effect right)
    (firstMap : Latent.passing store first = left')
    (secondMap : Latent.passing store second = right') :
    Latent.passing store (ty := .product left right) (first, second) = .product left' right' := by
  change Ty.product (Latent.passing store first) (Latent.passing store second) = _
  rw [firstMap, secondMap]

theorem passing_sum {left right left' right' : Ty}
    (first : Latent Effect left) (second : Latent Effect right)
    (firstMap : Latent.passing store first = left')
    (secondMap : Latent.passing store second = right') :
    Latent.passing store (ty := .sum left right) (first, second) = .sum left' right' := by
  change Ty.sum (Latent.passing store first) (Latent.passing store second) = _
  rw [firstMap, secondMap]

theorem passing_arrow {argument answer argument' answer' : Ty} (effect : Effect)
    (given : Latent Effect argument) (returned : Latent Effect answer)
    (givenMap : Latent.passing store given = argument')
    (returnedMap : Latent.passing store returned = answer') :
    Latent.passing store (ty := .arrow argument answer) (effect, given, returned) =
      Arrow store effect argument' answer' := by
  cases effect <;> simp only [Latent.passing, Arrow] <;> rw [givenMap, returnedMap]

theorem passing_thunk {answer answer' : Ty} {grade : Grade} (effect : Effect)
    (returned : Latent Effect answer)
    (returnedMap : Latent.passing store returned = answer') :
    Latent.passing store (ty := .thunk grade answer) (effect, returned) =
      Thunk store effect grade answer' := by
  cases effect <;> simp only [Latent.passing, Thunk] <;> rw [returnedMap]

def sequence {context : Ctx} {bound answer : Ty} {leftGrade rightGrade : Grade} :
    (left right : Effect) →
    Code (PassedContext store left context) leftGrade (PassedResult store left bound) →
    Code (PassedContext store right (bound :: context)) rightGrade (PassedResult store right answer) →
    Code (PassedContext store (left.join right) context) (leftGrade.join rightGrade)
      (PassedResult store (left.join right) answer)
  | .pure, .pure, first, rest => .bind first rest
  | .pure, .reads, first, rest => .bind (first.weaken store) (rest.rename swapTop)
  | .reads, .pure, first, rest => seq first (keep rest)
  | .reads, .reads, first, rest => seq first rest

def branch {context : Ctx} {left right answer : Ty} {grade : Grade} :
    (effect : Effect) → Val context (.sum left right) →
    Code (PassedContext store effect (left :: context)) grade (PassedResult store effect answer) →
    Code (PassedContext store effect (right :: context)) grade (PassedResult store effect answer) →
    Code (PassedContext store effect context) grade (PassedResult store effect answer)
  | .pure, scrutinee, first, second => .sumCases scrutinee first second
  | .reads, scrutinee, first, second =>
      .sumCases (scrutinee.weaken store) (first.rename swapTop) (second.rename swapTop)

/-- A value case split as evaluated: a value case split, or with the store
passed, a code case split whose branches run with the store. -/
def valueBranch {context : Ctx} {left right answer : Ty} :
    (effect : Effect) → Val context (.sum left right) →
    Evaluation store effect (left :: context) answer →
    Evaluation store effect (right :: context) answer →
    Evaluation store effect context answer
  | .pure, scrutinee, first, second => .valueSumCases scrutinee first second
  | .reads, scrutinee, first, second => branch .reads scrutinee first second

end Evaluation

end RePPL.Ch.Meaning.Memo.Translate
