module

public import RePPL.Ch.Meaning.Memo.Translate.Execution
public import RePPL.Ch.Meaning.Memo.Translate.Binder
public import RePPL.Ch.Meaning.Memo.Translate.Coercion
public import RePPL.Ch.Meaning.Rewrite.Global
public import RePPL.Ch.Meaning.Rewrite.Total
public import RePPL.Ch.Syntax.Type.Effect.Layer

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding


variable {carried : Carried} {base : Ctx}

/-- How a translation reads the table: the store-passing code for a read at a key. -/
abbrev Reader (carried : Carried) (base : Ctx) : Type :=
  {source target : Ctx} → Hole carried base source target → Val target carried.key →
    Evaluation carried.store .reads target carried.answer

mutual
inductive TranslatesAtWith (reader : Option (Reader carried base)) :
    {source target : Ctx} → Hole carried base source target → {grade : Grade} → {ty passed : Ty} →
    (effect : Effect) → (latent : Latent Effect ty) →
    Latent.passing carried.store latent = passed →
    Code source grade ty →
    Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed) → Prop
  | kept {source target : Ctx} {hole : Hole carried base source target} {grade : Grade} {ty : Ty}
      {code : Code source grade ty} {out : Code target grade ty}
      (found : PartialRenaming.renameOption code hole.drop = some out) :
      TranslatesAtWith reader hole .pure (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty) code out
  | ret {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {effect : Effect} {latent : Latent Effect ty}
      {mapped : Latent.passing carried.store latent = passed}
      {value : Val source ty} {out : Evaluation carried.store effect target passed} :
      TranslatesValWith reader hole effect latent mapped value out →
      TranslatesAtWith reader hole effect latent mapped (.ret value) (Evaluation.returned effect out)
  | raise {source target : Ctx} {hole : Hole carried base source target} {grade : Grade} {ty passed : Ty}
      {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {code : Code source grade ty} {out : Code target grade passed} (outSafe : Safe out Measure.Set.univ) :
      TranslatesAtWith reader hole .pure latent mapped code out →
      TranslatesAtWith reader hole .reads latent mapped code (keep out)
  | rewrite {source target : Ctx} {hole : Hole carried base source target} {grade : Grade} {ty passed : Ty}
      {effect : Effect} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {code other : Code source grade ty}
      {out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)}
      (refines : Rewrite.LawRefines other code) :
      TranslatesAtWith reader hole effect latent mapped code out →
      TranslatesAtWith reader hole effect latent mapped other out
  | bind {source target : Ctx} {hole : Hole carried base source target}
      {bound passedBound ty passed : Ty} {left right : Effect} {leftGrade rightGrade : Grade}
      {«given» : Latent Effect bound} {returned : Latent Effect ty}
      {givenMap : Latent.passing carried.store «given» = passedBound}
      {returnedMap : Latent.passing carried.store returned = passed}
      {first : Code source leftGrade bound} {rest : Code (bound :: source) rightGrade ty}
      {first' : Code (PassedContext carried.store left target) leftGrade (PassedResult carried.store left passedBound)}
      {rest' : Code (PassedContext carried.store right (passedBound :: target)) rightGrade
        (PassedResult carried.store right passed)}
      (binder : Binder hole «given» givenMap)
      (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
      (firstSafe' : Safe first' Measure.Set.univ) (restSafe' : Safe rest' Measure.Set.univ) :
      TranslatesAtWith reader hole left «given» givenMap first first' →
      TranslatesAtWith reader binder.extended right returned returnedMap rest rest' →
      TranslatesAtWith reader hole (left.join right) returned returnedMap (.bind first rest)
        (Evaluation.sequence left right first' rest')
  | lift {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {effect : Effect} {latent : Latent Effect ty}
      {mapped : Latent.passing carried.store latent = passed}
      {code : Code source .prob ty}
      {out : Code (PassedContext carried.store effect target) .prob (PassedResult carried.store effect passed)} :
      TranslatesAtWith reader hole effect latent mapped code out →
      TranslatesAtWith reader hole effect latent mapped (.lift code) (.lift out)
  | promote {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {effect : Effect} {latent : Latent Effect ty}
      {mapped : Latent.passing carried.store latent = passed}
      {code : Code source .sfin ty}
      {out : Code (PassedContext carried.store effect target) .sfin (PassedResult carried.store effect passed)} :
      TranslatesAtWith reader hole effect latent mapped code out →
      TranslatesAtWith reader hole effect latent mapped (.promote code) (.promote out)
  | total {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {code : Code source .sfin ty}
      {out : Code (PassedContext carried.store .reads target) .sfin (PassedResult carried.store .reads passed)}
      (fallback : Code (.sum .unit .unit :: Normalized ty :: source) .prob ty)
      (fallback' : Code (.sum .unit .unit :: Normalized (PassedResult carried.store .reads passed) ::
        PassedContext carried.store .reads target) .prob (PassedResult carried.store .reads passed))
      (fallbackSafe : ∀ region, Safe fallback region) (fallbackSafe' : ∀ region, Safe fallback' region)
      (codeSafe : Safe (Code.promote code) Measure.Set.univ) :
      TranslatesAtWith reader hole .reads latent mapped code out →
      TranslatesAtWith reader hole .reads latent mapped (Rewrite.total code fallback) (Rewrite.total out fallback')
  | bindValue {source target : Ctx} {hole : Hole carried base source target}
      {bound passedBound ty passed : Ty} {left right : Effect} {grade : Grade}
      {«given» : Latent Effect bound} {returned : Latent Effect ty}
      {givenMap : Latent.passing carried.store «given» = passedBound}
      {returnedMap : Latent.passing carried.store returned = passed}
      {first : Val source bound} {rest : Code (bound :: source) grade ty}
      {first' : Evaluation carried.store left target passedBound}
      {rest' : Code (PassedContext carried.store right (passedBound :: target)) grade (PassedResult carried.store right passed)}
      (binder : Binder hole «given» givenMap)
      (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
      (firstSafe' : Execution.valueSafe left first') (restSafe' : Safe rest' Measure.Set.univ) :
      TranslatesValWith reader hole left «given» givenMap first first' →
      TranslatesAtWith reader binder.extended right returned returnedMap rest rest' →
      TranslatesAtWith reader hole (left.join right) returned returnedMap (rest.instantiate first)
        (Evaluation.bindCode left right first' rest')
  | thunkForce {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {grade : Grade} {effect : Effect} {latent : Latent Effect ty}
      {mapped : Latent.passing carried.store latent = passed}
      {value : Val source (.thunk grade ty)} {out : Val target (Evaluation.Thunk carried.store effect grade passed)}
      (outSafe : Safe out Measure.Set.univ) :
      TranslatesValWith reader hole .pure (effect, latent) (Evaluation.passing_thunk effect latent mapped) value out →
      TranslatesAtWith reader hole effect latent mapped (.force value) (Evaluation.forceAt effect out)
  | sumCases {source target : Ctx} {hole : Hole carried base source target} {left right ty passed : Ty}
      {grade : Grade} {effect : Effect} {latent : Latent Effect ty}
      {mapped : Latent.passing carried.store latent = passed}
      {scrutinee : Val source (.sum left right)} {kept : Val target (.sum left right)}
      {first : Code (left :: source) grade ty} {second : Code (right :: source) grade ty}
      {first' : Code (PassedContext carried.store effect (left :: target)) grade (PassedResult carried.store effect passed)}
      {second' : Code (PassedContext carried.store effect (right :: target)) grade (PassedResult carried.store effect passed)}
      (found : PartialRenaming.renameOption scrutinee hole.drop = some kept)
      (scrutineeSafe : Safe scrutinee Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
      (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
      (firstSafe' : Safe first' Measure.Set.univ) (secondSafe' : Safe second' Measure.Set.univ) :
      TranslatesAtWith reader (.there left hole) effect latent mapped first first' →
      TranslatesAtWith reader (.there right hole) effect latent mapped second second' →
      TranslatesAtWith reader hole effect latent mapped (.sumCases scrutinee first second)
        (Evaluation.branch effect kept first' second')
  | foldM {source target : Ctx} {hole : Hole carried base source target} {grade : Grade}
      {element state passed : Ty} {latent : Latent Effect state}
      {mapped : Latent.passing carried.store latent = passed}
      {initial : Code source grade state} {step : Code (element :: state :: source) grade state}
      {rows : Val source (.list element)} {kept : Val target (.list element)}
      {initial' : Code (carried.store :: target) grade (.product passed carried.store)}
      {step' : Code (carried.store :: element :: passed :: target) grade (.product passed carried.store)}
      (binder : Binder hole latent mapped)
      (found : PartialRenaming.renameOption rows hole.drop = some kept)
      (rowsSafe : Safe rows Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
      (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
      (initialSafe' : Safe initial' Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ) :
      TranslatesAtWith reader hole .reads latent mapped initial initial' →
      TranslatesAtWith reader (.there element binder.extended) .reads latent mapped step step' →
      TranslatesAtWith reader hole .reads latent mapped (.foldM initial step rows)
        (.foldM initial' (step'.subst foldSubst) (kept.weaken carried.store))
  | stateFix {source target : Ctx} {hole : Hole carried base source target} {grade : Grade}
      {state answer : Ty} {initial : Val source state} {kept : Val target state}
      {step : Code (state :: source) grade (.sum state answer)}
      {step' : Code (carried.store :: state :: target) grade (.product (.sum state answer) carried.store)}
      (found : PartialRenaming.renameOption initial hole.drop = some kept)
      (initialSafe : Safe initial Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
      (stepSafe : Safe step Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ) :
      TranslatesAtWith reader (.there state hole) .reads (Latent.fill .pure (.sum state answer))
        (Latent.passing_fill_pure carried.store (.sum state answer)) step step' →
      TranslatesAtWith reader hole .reads (Latent.fill .pure answer) (Latent.passing_fill_pure carried.store answer)
        (Code.stateFix initial step)
        (Code.stateFix (.pair (kept.weaken carried.store) (.var .head)) (outcome step'))
  | rankCall {source target : Ctx} {hole : Hole carried base source target}
      {state answer : Ty} {sourceVar : Var source (RankAgain state answer)}
      {targetVar : Var target (RankAgainCarried carried.store state answer)}
      {argument : Val source state} {argument' : Val target state}
      (varFound : Hole.RankVar hole sourceVar targetVar)
      (argFound : PartialRenaming.renameOption argument hole.drop = some argument')
      (argumentSafe : Safe argument Measure.Set.univ) (argumentSafe' : Safe argument' Measure.Set.univ) :
      TranslatesAtWith reader hole .reads (Latent.fill .pure (.sum .unit answer))
        (Latent.passing_fill_pure carried.store (.sum .unit answer))
        (.force (.app (.var sourceVar) argument)) (callRankAgain targetVar argument')
  | rankFix {source target : Ctx} {hole : Hole carried base source target}
      {state answer rankTy : Ty} {order : RankType rankTy} {rank : Val [state] rankTy}
      {initial : Val source state} {kept : Val target state}
      {body : Code (state :: RankAgain state answer :: source) .prob answer}
      {body' : Code (carried.store :: state :: RankAgainCarried carried.store state answer :: target) .prob
        (.product answer carried.store)}
      (found : PartialRenaming.renameOption initial hole.drop = some kept)
      (rankSafe : Safe rank Measure.Set.univ)
      (initialSafe : Safe initial Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
      (bodySafe : Safe body Measure.Set.univ) (bodySafe' : Safe body' Measure.Set.univ) :
      TranslatesAtWith reader (.there state (.rankAgain state answer hole)) .reads
        (Latent.fill .pure answer) (Latent.passing_fill_pure carried.store answer) body body' →
      TranslatesAtWith reader hole .reads (Latent.fill .pure answer)
        (Latent.passing_fill_pure carried.store answer)
        (Code.rankFix order rank initial body)
        (Code.rankFix order (rankPair rank) (.pair (kept.weaken carried.store) (.var .head))
          (body'.subst rankUnpair))
inductive TranslatesValWith (reader : Option (Reader carried base)) :
    {source target : Ctx} → Hole carried base source target → {ty passed : Ty} →
    (effect : Effect) → (latent : Latent Effect ty) →
    Latent.passing carried.store latent = passed →
    Val source ty → Evaluation carried.store effect target passed → Prop
  | kept {source target : Ctx} {hole : Hole carried base source target} {ty : Ty}
      {value : Val source ty} {out : Val target ty}
      (found : PartialRenaming.renameOption value hole.drop = some out) :
      TranslatesValWith reader hole .pure (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty) value out
  | var {source target : Ctx} {hole : Hole carried base source target} {ty : Ty}
      (boundVar : Var source ty) (image : Hole.Image carried target ty)
      (found : hole.image? boundVar = some image) :
      TranslatesValWith reader hole .pure image.latent image.mapped (.var boundVar) (.var image.targetVar)
  | readSome {r : Reader carried base} (hasReader : reader = @Option.some (Reader carried base) r)
      {source target : Ctx} {hole : Hole carried base source target}
      {key : Val source carried.key} {key' : Val target carried.key}
      (found : PartialRenaming.renameOption key hole.drop = some key')
      (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ) :
      TranslatesValWith reader hole .reads (Latent.fill .pure carried.answer)
        (Latent.passing_fill_pure carried.store carried.answer) (readAt hole key) (r hole key')
  | raise {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {value : Val source ty} {out : Val target passed} (outSafe : Safe out Measure.Set.univ) :
      TranslatesValWith reader hole .pure latent mapped value out →
      TranslatesValWith reader hole .reads latent mapped value (Evaluation.raise out)
  | rewrite {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {effect : Effect} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {value other : Val source ty} {out : Evaluation carried.store effect target passed}
      (refines : Rewrite.LawRefines other value) :
      TranslatesValWith reader hole effect latent mapped value out →
      TranslatesValWith reader hole effect latent mapped other out
  | returning {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
      {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
      {value : Val source ty} {out : Evaluation carried.store .reads target passed} :
      TranslatesAtWith reader hole .reads latent mapped (.ret value) out →
      TranslatesValWith reader hole .reads latent mapped value out
  | coerce {source target : Ctx} {hole : Hole carried base source target} {ty : Ty}
      (lower upper : Latent Effect ty) (below : lower.le upper = true)
      {value : Val source ty} {out : Val target (Latent.passing carried.store lower)}
      (outSafe : Safe out Measure.Set.univ) :
      TranslatesValWith reader hole .pure lower rfl value out →
      TranslatesValWith reader hole .pure upper rfl value (Coercion.value carried.store ty lower upper below out)
  | bind {source target : Ctx} {hole : Hole carried base source target}
      {bound passedBound ty passed : Ty} {left right : Effect}
      {«given» : Latent Effect bound} {returned : Latent Effect ty}
      {givenMap : Latent.passing carried.store «given» = passedBound}
      {returnedMap : Latent.passing carried.store returned = passed}
      {first : Val source bound} {rest : Val (bound :: source) ty}
      {first' : Evaluation carried.store left target passedBound}
      {rest' : Evaluation carried.store right (passedBound :: target) passed}
      (binder : Binder hole «given» givenMap)
      (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
      (firstSafe' : Execution.valueSafe left first') (restSafe' : Execution.valueSafe right rest') :
      TranslatesValWith reader hole left «given» givenMap first first' →
      TranslatesValWith reader binder.extended right returned returnedMap rest rest' →
      TranslatesValWith reader hole (left.join right) returned returnedMap (rest.instantiate first)
        (Evaluation.bind left right first' rest')
  | pair {source target : Ctx} {hole : Hole carried base source target}
      {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
      {firstMap : Latent.passing carried.store first = left'}
      {secondMap : Latent.passing carried.store second = right'}
      {firstValue : Val source left} {secondValue : Val source right}
      {first' : Val target left'} {second' : Val target right'} :
      TranslatesValWith reader hole .pure first firstMap firstValue first' →
      TranslatesValWith reader hole .pure second secondMap secondValue second' →
      TranslatesValWith reader hole .pure (first, second) (Evaluation.passing_pair first second firstMap secondMap)
        (.pair firstValue secondValue) (Phrase.pair first' second')
  | projectFirst {source target : Ctx} {hole : Hole carried base source target}
      {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
      {firstMap : Latent.passing carried.store first = left'}
      {secondMap : Latent.passing carried.store second = right'}
      {value : Val source (.product left right)} {out : Val target (.product left' right')}
      (valueSafe : Safe value Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
      TranslatesValWith reader hole .pure (first, second) (Evaluation.passing_pair first second firstMap secondMap)
        value out →
      TranslatesValWith reader hole .pure first firstMap (.projectFirst value) (.projectFirst out)
  | projectSecond {source target : Ctx} {hole : Hole carried base source target}
      {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
      {firstMap : Latent.passing carried.store first = left'}
      {secondMap : Latent.passing carried.store second = right'}
      {value : Val source (.product left right)} {out : Val target (.product left' right')}
      (valueSafe : Safe value Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
      TranslatesValWith reader hole .pure (first, second) (Evaluation.passing_pair first second firstMap secondMap)
        value out →
      TranslatesValWith reader hole .pure second secondMap (.projectSecond value) (.projectSecond out)
  | app {source target : Ctx} {hole : Hole carried base source target}
      {argument answer argument' answer' : Ty} {effect : Effect}
      {«given» : Latent Effect argument} {returned : Latent Effect answer}
      {givenMap : Latent.passing carried.store «given» = argument'}
      {returnedMap : Latent.passing carried.store returned = answer'}
      {function : Val source (.arrow argument answer)} {argumentValue : Val source argument}
      {function' : Val target (Evaluation.Arrow carried.store effect argument' answer')}
      {argumentValue' : Val target argument'}
      (functionSafe' : Safe function' Measure.Set.univ) (argumentSafe' : Safe argumentValue' Measure.Set.univ) :
      TranslatesValWith reader hole .pure (effect, «given», returned)
        (Evaluation.passing_arrow effect «given» returned givenMap returnedMap) function function' →
      TranslatesValWith reader hole .pure «given» givenMap argumentValue argumentValue' →
      TranslatesValWith reader hole effect returned returnedMap (.app function argumentValue)
        (Evaluation.call effect function' argumentValue')
  | lam {source target : Ctx} {hole : Hole carried base source target}
      {argument answer argument' answer' : Ty} {effect : Effect}
      {«given» : Latent Effect argument} {returned : Latent Effect answer}
      {givenMap : Latent.passing carried.store «given» = argument'}
      {returnedMap : Latent.passing carried.store returned = answer'}
      {inner : Val (argument :: source) answer}
      {out : Evaluation carried.store effect (argument' :: target) answer'}
      (binder : Binder hole «given» givenMap)
      (outSafe : Execution.valueSafe effect out) :
      TranslatesValWith reader binder.extended effect returned returnedMap inner out →
      TranslatesValWith reader hole .pure (effect, «given», returned)
        (Evaluation.passing_arrow effect «given» returned givenMap returnedMap)
        (.lam inner) (Evaluation.lambda effect out)
  | valueSumCases {source target : Ctx} {hole : Hole carried base source target}
      {left right left' right' ty passed : Ty} {effect : Effect}
      {first : Latent Effect left} {second : Latent Effect right} {latent : Latent Effect ty}
      {firstMap : Latent.passing carried.store first = left'}
      {secondMap : Latent.passing carried.store second = right'}
      {mapped : Latent.passing carried.store latent = passed}
      {scrutinee : Val source (.sum left right)} {scrutinee' : Val target (.sum left' right')}
      {firstBranch : Val (left :: source) ty} {secondBranch : Val (right :: source) ty}
      {firstBranch' : Evaluation carried.store effect (left' :: target) passed}
      {secondBranch' : Evaluation carried.store effect (right' :: target) passed}
      (firstBinder : Binder hole first firstMap) (secondBinder : Binder hole second secondMap)
      (scrutineeSafe : Safe scrutinee Measure.Set.univ) (scrutineeSafe' : Safe scrutinee' Measure.Set.univ)
      (firstSafe : Safe firstBranch Measure.Set.univ) (secondSafe : Safe secondBranch Measure.Set.univ)
      (firstSafe' : Execution.valueSafe effect firstBranch')
      (secondSafe' : Execution.valueSafe effect secondBranch') :
      TranslatesValWith reader hole .pure (first, second) (Evaluation.passing_sum first second firstMap secondMap)
        scrutinee scrutinee' →
      TranslatesValWith reader firstBinder.extended effect latent mapped firstBranch firstBranch' →
      TranslatesValWith reader secondBinder.extended effect latent mapped secondBranch secondBranch' →
      TranslatesValWith reader hole effect latent mapped (.valueSumCases scrutinee firstBranch secondBranch)
        (Evaluation.valueBranch effect scrutinee' firstBranch' secondBranch')
  | fold {source target : Ctx} {hole : Hole carried base source target}
      {children : Children} {fields : Fields children} {results results' : List Ty} {sort : Nat}
      {latents : Latents results}
      {passes : ∀ sort, Latent.passing carried.store (latents.get sort) = results'.getD sort .unit}
      {mapped : Latent.passing carried.store (Ty.algebraLatent fields latents) = Ty.algebra fields results'}
      {algebra : Val source (Ty.algebra fields results)} {tree : Val source (.data children fields sort)}
      {algebra' : Val target (Ty.algebra fields results')} {tree' : Val target (.data children fields sort)} :
      TranslatesValWith reader hole .pure (Ty.algebraLatent fields latents) mapped algebra algebra' →
      TranslatesValWith reader hole .pure (Latent.fill .pure _) (Latent.passing_fill_pure carried.store _) tree tree' →
      TranslatesValWith reader hole .pure (latents.get sort) (passes sort)
        (.fold algebra tree ⟨rfl⟩) (Phrase.fold algebra' tree' ⟨rfl⟩)
  | thunk {source target : Ctx} {hole : Hole carried base source target}
      {grade : Grade} {answer passed : Ty} {effect : Effect} {latent : Latent Effect answer}
      {mapped : Latent.passing carried.store latent = passed}
      {code : Code source grade answer}
      {out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)}
      (outSafe : Safe out Measure.Set.univ) :
      TranslatesAtWith reader hole effect latent mapped code out →
      TranslatesValWith reader hole .pure (effect, latent) (Evaluation.passing_thunk effect latent mapped)
        (.thunk code) (Evaluation.thunk effect out)
end

abbrev TranslatesAt (reader : Reader carried base)
    {source target : Ctx} (hole : Hole carried base source target) {grade : Grade} {ty passed : Ty}
    (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (code : Code source grade ty)
    (out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)) : Prop :=
  TranslatesAtWith (some reader) hole effect latent mapped code out

abbrev TranslatesVal (reader : Reader carried base)
    {source target : Ctx} (hole : Hole carried base source target) {ty passed : Ty}
    (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (value : Val source ty) (out : Evaluation carried.store effect target passed) : Prop :=
  TranslatesValWith (some reader) hole effect latent mapped value out

theorem TranslatesAt.ret {reader : Reader carried base} {source target : Ctx}
    {hole : Hole carried base source target} {ty passed : Ty}
    {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed}
    {value : Val source ty} {out : Evaluation carried.store effect target passed} :
    TranslatesVal reader hole effect latent mapped value out →
    TranslatesAt reader hole effect latent mapped (.ret value) (Evaluation.returned effect out) :=
  TranslatesAtWith.ret

theorem TranslatesValWith.read {reader : Reader carried base} {source target : Ctx}
    {hole : Hole carried base source target}
    {key : Val source carried.key} {key' : Val target carried.key}
    (found : PartialRenaming.renameOption key hole.drop = some key')
    (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ) :
    TranslatesValWith (some reader) hole .reads (Latent.fill .pure carried.answer)
      (Latent.passing_fill_pure carried.store carried.answer) (readAt hole key) (reader hole key') :=
  .readSome rfl found keySafe keySafe'

theorem TranslatesVal.read {reader : Reader carried base} {source target : Ctx}
    {hole : Hole carried base source target}
    {key : Val source carried.key} {key' : Val target carried.key}
    (found : PartialRenaming.renameOption key hole.drop = some key')
    (keySafe : Safe key Measure.Set.univ) (keySafe' : Safe key' Measure.Set.univ) :
    TranslatesVal reader hole .reads (Latent.fill .pure carried.answer)
      (Latent.passing_fill_pure carried.store carried.answer) (readAt hole key) (reader hole key') :=
  .readSome rfl found keySafe keySafe'

end RePPL.Ch.Meaning.Memo.Translate
