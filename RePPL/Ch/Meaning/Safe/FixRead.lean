module

public import RePPL.Ch.Meaning.Safe.Core
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel

section FixRead

variable {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
  {scope : FixScope state result context current} {invariant : Invariant state context}
  {region : Region current}

/-- A call's positive reading exists where `fixCallAt` reads its function at
its argument. -/
@[trust_claim] theorem fixRead_app {argument ty : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase current (.val (.arrow argument ty))}
    {value : Syntax.Core.Phrase current (.val argument)}
    (call : (fixCallAt scope invariant region function (denoteOn value region)
      (scope.omits value)).Dom) :
    (fixRead (Syntax.Core.Phrase.app function value) scope invariant region).Dom :=
  call

/-- A force's positive reading exists where its result is the recursion's and
its suspension's reading exists. -/
@[trust_claim] theorem fixRead_force {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase current (.val (.thunk grade ty))} (same : ty = result)
    (childRead : (fixRead child scope invariant region).Dom) :
    (fixRead (Syntax.Core.Phrase.force child) scope invariant region).Dom :=
  ⟨same, childRead⟩

/-- A bind's positive reading exists where its source's does and its body's
does on a measurable continuation region on which every approximant's source
puts all its mass. -/
@[trust_claim] theorem fixRead_bind {left right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    (sourceRead : (fixChild scope source (denoteOn source region)
      (fixRead source scope invariant region)).Dom)
    (continuation : Region (first :: current))
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodyRead : (fixChild (scope.cons first) body (denoteOn body continuation)
      (fixRead body (scope.cons first) invariant continuation)).Dom)
    (safe : ∀ family point,
      SFinite.safe
        (((fixChild scope source (denoteOn source region)
              (fixRead source scope invariant region)).get
            sourceRead).operator
          family)
        (region.bindRegion continuation) point) :
    (fixRead (Syntax.Core.Phrase.bind source body) scope invariant region).Dom :=
  ⟨sourceRead, continuation, measurable, bodyRead, safe⟩

/-- A case split's positive reading exists where its scrutinee never names
`again`, is safe, and each branch's reading exists where the scrutinee selects
it. -/
@[trust_claim] theorem fixRead_sumCases {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    (omitted : scope.omits scrutinee = true) (scrutineeSafe : Safe scrutinee region)
    (firstRead : (fixChild (scope.cons left) first
      (denoteOn first (region.leftCases ((denoteOn scrutinee region).get scrutineeSafe)))
      (fixRead first (scope.cons left) invariant
        (region.leftCases ((denoteOn scrutinee region).get scrutineeSafe)))).Dom)
    (secondRead : (fixChild (scope.cons right) second
      (denoteOn second (region.rightCases ((denoteOn scrutinee region).get scrutineeSafe)))
      (fixRead second (scope.cons right) invariant
        (region.rightCases ((denoteOn scrutinee region).get scrutineeSafe)))).Dom) :
    (fixRead (Syntax.Core.Phrase.sumCases scrutinee first second) scope invariant region).Dom :=
  ⟨omitted, scrutineeSafe, firstRead, secondRead⟩

/-- A positive reading exists only at a call, a force, a bind or a case split. -/
@[trust_claim] theorem fixRead_shape {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase current judgment}
    (exists_ : (fixRead phrase scope invariant region).Dom) :
    match phrase with
    | .app _ _ | .force _ | .bind _ _ | .sumCases _ _ _ => True
    | _ => False := by
  cases phrase
  case app => exact True.intro
  case force => exact True.intro
  case bind => exact True.intro
  case sumCases => exact True.intro
  all_goals exact exists_

/-- Where a call's positive reading exists, `fixCallAt` reads its function at
its argument. -/
@[trust_claim] theorem fixRead_app_call {argument ty : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase current (.val (.arrow argument ty))}
    {value : Syntax.Core.Phrase current (.val argument)}
    (exists_ : (fixRead (Syntax.Core.Phrase.app function value) scope invariant region).Dom) :
    (fixCallAt scope invariant region function (denoteOn value region) (scope.omits value)).Dom :=
  exists_

/-- Where a force's positive reading exists, its result is the recursion's. -/
@[trust_claim] theorem fixRead_force_same {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase current (.val (.thunk grade ty))}
    (exists_ : (fixRead (Syntax.Core.Phrase.force child) scope invariant region).Dom) :
    ty = result :=
  exists_.1

/-- Where a force's positive reading exists, its suspension's does. -/
@[trust_claim] theorem fixRead_force_child {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase current (.val (.thunk grade ty))}
    (exists_ : (fixRead (Syntax.Core.Phrase.force child) scope invariant region).Dom) :
    (fixRead child scope invariant region).Dom :=
  exists_.2

/-- A call's positive reading is the approximant read at `fixCallAt`'s point. -/
@[trust_claim] theorem fixRead_app_get {argument ty : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase current (.val (.arrow argument ty))}
    {value : Syntax.Core.Phrase current (.val argument)}
    (exists_ : (fixRead (Syntax.Core.Phrase.app function value) scope invariant region).Dom) :
    (fixRead (Syntax.Core.Phrase.app function value) scope invariant region).get exists_ =
      (fixCallAt scope invariant region function (denoteOn value region) (scope.omits value)).get
        (fixRead_app_call exists_) :=
  (rfl)

/-- A force's positive reading calls its suspension's reading. -/
@[trust_claim] theorem fixRead_force_get {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase current (.val (.thunk grade ty))}
    (exists_ : (fixRead (Syntax.Core.Phrase.force child) scope invariant region).Dom) :
    (fixRead (Syntax.Core.Phrase.force child) scope invariant region).get exists_ =
      Eq.ndrec
        (motive := fun ty =>
          SFinite.PositiveMap invariant.space (Space.Types.space result) region.space
            (Space.Types.space ty))
        (SFinite.PositiveMap.call
          ((fixRead child scope invariant region).get (fixRead_force_child exists_)))
        (fixRead_force_same exists_).symm :=
  (rfl)

/-- Where a bind's positive reading exists, its source's does. -/
@[trust_claim] theorem fixRead_bind_source {left right : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    (exists_ : (fixRead (Syntax.Core.Phrase.bind source body) scope invariant region).Dom) :
    (fixChild scope source (denoteOn source region) (fixRead source scope invariant region)).Dom :=
  exists_.1

/-- Where a bind's positive reading exists, there is a measurable continuation
region on which its body's reading exists and every approximant's source puts
all its mass. -/
@[trust_claim] theorem fixRead_bind_rest {left right : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    (exists_ : (fixRead (Syntax.Core.Phrase.bind source body) scope invariant region).Dom) :
    ∃ continuation : Region (first :: current),
      (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
          (region.bindRegion continuation) ∧
        (fixChild (scope.cons first) body (denoteOn body continuation)
          (fixRead body (scope.cons first) invariant continuation)).Dom ∧
        ∀ family point,
          SFinite.safe
            (((fixChild scope source (denoteOn source region)
                  (fixRead source scope invariant region)).get
                (fixRead_bind_source exists_)).operator
              family)
            (region.bindRegion continuation) point :=
  exists_.2

/-- Where a case split's positive reading exists, its scrutinee never names
`again`. -/
@[trust_claim] theorem fixRead_sumCases_omits {left right ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    (exists_ : (fixRead (Syntax.Core.Phrase.sumCases scrutinee first second) scope invariant
      region).Dom) : scope.omits scrutinee = true :=
  exists_.1

/-- Where a case split's positive reading exists, its scrutinee is safe. -/
@[trust_claim] theorem fixRead_sumCases_scrutinee {left right ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    (exists_ : (fixRead (Syntax.Core.Phrase.sumCases scrutinee first second) scope invariant
      region).Dom) : Safe scrutinee region :=
  exists_.2.1

/-- Where a case split's positive reading exists, its left branch's reading
exists where the scrutinee selects it. -/
@[trust_claim] theorem fixRead_sumCases_first {left right ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    (exists_ : (fixRead (Syntax.Core.Phrase.sumCases scrutinee first second) scope invariant
      region).Dom) :
    (fixChild (scope.cons left) first
      (denoteOn first
        (region.leftCases (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))
      (fixRead first (scope.cons left) invariant
        (region.leftCases
          (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))).Dom :=
  exists_.2.2.1

/-- Where a case split's positive reading exists, its right branch's reading
exists where the scrutinee selects it. -/
@[trust_claim] theorem fixRead_sumCases_second {left right ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    (exists_ : (fixRead (Syntax.Core.Phrase.sumCases scrutinee first second) scope invariant
      region).Dom) :
    (fixChild (scope.cons right) second
      (denoteOn second
        (region.rightCases (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))
      (fixRead second (scope.cons right) invariant
        (region.rightCases
          (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))).Dom :=
  exists_.2.2.2

/-- A bind's positive reading at an approximant glues its source's reading with
its continuation's reading on the chosen region. -/
@[trust_claim] theorem fixRead_bind_apply {first resultTy : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade} (source : Syntax.Core.Phrase current (.code left first))
    (body : Syntax.Core.Phrase (first :: current) (.code right resultTy))
    (scope : FixScope state result context current) (invariant : Invariant state context)
    (region : Region current) (exists_ : (fixRead (.bind source body) scope invariant region).Dom)
    (family : SFinite.FamilyHom invariant.space (Space.Types.space result))
    (point : region.space.Carrier) :
    ((fixRead (.bind source body) scope invariant region).get exists_).operator family point =
      SFinite.glue
        (((fixChild scope source (denoteOn source region)
              (fixRead source scope invariant region)).get
            (fixRead_bind_source exists_)).operator
          family)
        (Classical.choose_spec (fixRead_bind_rest exists_)).1
        ((((fixChild (scope.cons first) body
                (denoteOn body (Classical.choose (fixRead_bind_rest exists_)))
                (fixRead body (scope.cons first) invariant
                  (Classical.choose (fixRead_bind_rest exists_)))).get
              (Classical.choose_spec (fixRead_bind_rest exists_)).2.1).precomp
            (region.bindMap (Classical.choose (fixRead_bind_rest exists_)))).operator
          family)
        point :=
  congrArg (fun law : SFinite.FamilyHom region.space (Space.Types.space resultTy) => law point)
    (SFinite.PositiveMap.bindContext_extendZero_operator _ _ _ family)

/-- A case split's positive reading selects each branch's reading on the side
its scrutinee takes. -/
@[trust_claim] theorem fixRead_sumCases_get {left right resultTy : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade resultTy))
    (second : Syntax.Core.Phrase (right :: current) (.code grade resultTy))
    (scope : FixScope state result context current) (invariant : Invariant state context)
    (region : Region current)
    (exists_ : (fixRead (.sumCases scrutinee first second) scope invariant region).Dom) :
    (fixRead (.sumCases scrutinee first second) scope invariant region).get exists_ =
      SFinite.PositiveMap.cases
        (Hom.leftRegion_measurable
          (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_)))
        (((fixChild (scope.cons left) first
              (denoteOn first
                (region.leftCases
                  (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))
              (fixRead first (scope.cons left) invariant
                (region.leftCases
                  (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))).get
            (fixRead_sumCases_first exists_)).precomp
          (region.leftCasesMap _))
        (((fixChild (scope.cons right) second
              (denoteOn second
                (region.rightCases
                  (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))
              (fixRead second (scope.cons right) invariant
                (region.rightCases
                  (meaningOn scrutinee region (fixRead_sumCases_scrutinee exists_))))).get
            (fixRead_sumCases_second exists_)).precomp
          (region.rightCasesMap _)) :=
  (rfl)

end FixRead

end RePPL.Ch.Meaning.Safe
