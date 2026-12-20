module

public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Syntax.Walk
public import RePPL.Ch.Meaning.FirstOrder.Buildable
public import RePPL.Refinement
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Probability

namespace Safe

open Refinement (lifted both)
open Meaning.FirstOrder.Buildable (ResultEvidence)

@[trust_claim] noncomputable def _root_.RePPL.Ch.Meaning.Safe.build? :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      (region : Meaning.Safe.Region context) →
      Refinement.{0, 1} (Meaning.Safe phrase region)
  | _, _, .var boundVar, _ => .solved (Meaning.Safe.var boundVar)
  | _, _, .unit, _ => .solved Meaning.Safe.unit
  | _, _, .literal form value, _ => .solved (Meaning.Safe.literal form value)
  | _, _, .nullary op, _ => .solved (Meaning.Safe.nullary op)
  | _, _, .argsNil, _ => .solved Meaning.Safe.argsNil
  | _, _, .fail, _ => .solved Meaning.Safe.failOn
  | _, _, .atomEq left right, region =>
      (both (build? left region) (build? right region)).map fun held =>
        Meaning.Safe.atomEq held.1 held.2
  | _, _, .indexEq left right, region =>
      (both (build? left region) (build? right region)).map fun held =>
        Meaning.Safe.indexEq held.1 held.2
  | _, _, .indexArith op left right, region =>
      (both (build? left region) (build? right region)).map fun held =>
        Meaning.Safe.indexArith op held.1 held.2
  | _, _, .unary op child, region => (build? child region).map (Meaning.Safe.unary op)
  | _, _, .binary op left right, region =>
      (both (build? left region) (build? right region)).map fun held =>
        Meaning.Safe.binary op held.1 held.2
  | _, _, .pair left right, region =>
      (both (build? left region) (build? right region)).map fun held =>
        Meaning.Safe.pair held.1 held.2
  | _, _, .projectFirst child, region => (build? child region).map Meaning.Safe.projectFirst
  | _, _, .projectSecond child, region => (build? child region).map Meaning.Safe.projectSecond
  | _, _, .inl child, region => (build? child region).map Meaning.Safe.inl
  | _, _, .inr child, region => (build? child region).map Meaning.Safe.inr
  | _, _, .valueSumCases scrutinee first second, region =>
      ((build? scrutinee region).andThen fun safe =>
          both (build? first (region.leftCases ((Meaning.Safe.denoteOn scrutinee region).get safe)))
            (build? second
              (region.rightCases ((Meaning.Safe.denoteOn scrutinee region).get safe)))).map
        fun held =>
          Meaning.Safe.valueSumCasesOn held.1
            (Meaning.Safe.meaningOn_eq_get scrutinee region held.1 ▸ held.2.1)
            (Meaning.Safe.meaningOn_eq_get scrutinee region held.1 ▸ held.2.2)
  | _, _, .lam (argument := argument) body, region =>
      (build? body (region.extend argument)).map Meaning.Safe.lamOn
  | _, _, .app function argument, region =>
      (both (build? function region) (build? argument region)).map fun held =>
        Meaning.Safe.app held.1 held.2
  | _, _, .ite condition first second, region =>
      ((build? condition region).andThen fun safe =>
          both
            (build? first
              (region.restrict (region.holds ((Meaning.Safe.denoteOn condition region).get safe))))
            (build? second
              (region.restrict (Measure.Set.complement
                (region.holds ((Meaning.Safe.denoteOn condition region).get safe)))))).map
        fun held =>
          Meaning.Safe.iteOn held.1
            (Meaning.Safe.meaningOn_eq_get condition region held.1 ▸ held.2.1)
            (Meaning.Safe.meaningOn_eq_get condition region held.1 ▸ held.2.2)
  | _, _, .reduce op numeric child, region =>
      (build? child region).map (Meaning.Safe.reduce op numeric)
  | _, _, .tabulate (shape := shape) body, region =>
      (build? body (region.extend (.index shape))).map Meaning.Safe.tabulateOn
  | _, _, .tensorIndex tensor index, region =>
      (both (build? tensor region) (build? index region)).map fun held =>
        Meaning.Safe.tensorIndex held.1 held.2
  | _, _, .dotGeneral spec numeric valid lhs rhs, region =>
      (both (build? lhs region) (build? rhs region)).map fun held =>
        Meaning.Safe.dotGeneral spec numeric valid held.1 held.2
  | _, _, .scatterAdd numeric baseTensor indices updates, region =>
      (both (build? baseTensor region)
        (both (build? indices region) (build? updates region))).map fun held =>
          Meaning.Safe.scatterAdd numeric held.1 held.2.1 held.2.2
  | _, _, .roll child, region => (build? child region).map Meaning.Safe.roll
  | _, _, .unroll child _, region => (build? child region).map Meaning.Safe.unroll
  | _, _, .fold algebra tree _, region =>
      (both (build? algebra region) (build? tree region)).map fun held =>
        Meaning.Safe.fold held.1 held.2
  | _, _, .argsCons first rest, region =>
      (both (build? first region) (build? rest region)).map fun held =>
        Meaning.Safe.argsCons held.1 held.2
  | _, _, .thunk body, region => (build? body region).map Meaning.Safe.thunk
  | _, _, .ret value, region => (build? value region).map Meaning.Safe.ret
  | _, _, .prim primitive arguments, region =>
      (build? arguments region).map (Meaning.Safe.prim primitive)
  | _, _, .lift body, region => (build? body region).map Meaning.Safe.lift
  | _, _, .bind (first := first) source body, region =>
      (both (build? source region) (build? body (region.extend first))).map fun held =>
        Meaning.Safe.Meaning.bind_safe source body held.1 held.2
  | _, _, .score weight, region => (build? weight region).map Meaning.Safe.score
  | _, _, .sumCases scrutinee first second, region =>
      ((build? scrutinee region).andThen fun safe =>
          both (build? first (region.leftCases ((Meaning.Safe.denoteOn scrutinee region).get safe)))
            (build? second
              (region.rightCases ((Meaning.Safe.denoteOn scrutinee region).get safe)))).map
        fun held =>
          Meaning.Safe.sumCases held.1
            (Meaning.Safe.meaningOn_eq_get scrutinee region held.1 ▸ held.2.1)
            (Meaning.Safe.meaningOn_eq_get scrutinee region held.1 ▸ held.2.2)
  | _, _, .superpose (index := index) countable body, region =>
      (build? body (region.extend index)).map (Meaning.Safe.superpose countable)
  | _, _, .mem (key := key) (result := result) keyEvidence body, region =>
      (both (build? body (region.extend key))
          (Meaning.Space.Memo.MemoResult.plan keyEvidence result)).map
        fun held => Meaning.Safe.memOn keyEvidence held.1 held.2
  | _, _, .memRec (key := key) (result := result) keyEvidence order rank body, region =>
      (both (lifted (Syntax.Core.Pure rank))
        (both (lifted (Syntax.FirstOrder result))
          (build? body ((region.extend (.arrow key (.sum .unit result))).extend key)))).map
        fun held => Meaning.Safe.memRecOn keyEvidence order held.1 held.2.1 held.2.2
  | _, _, .vmap values body, region =>
      ((build? values region).andThen fun safe =>
          build? body (region.lanes ((Meaning.Safe.denoteOn values region).get safe))).map
        fun held =>
          Meaning.Safe.vmap held.1 (Meaning.Safe.meaningOn_eq_get values region held.1 ▸ held.2)
  | _, _, .force child, region => (build? child region).map Meaning.Safe.force
  | _, _, .promote body, region =>
      ((build? body region).andThen fun safe =>
          lifted (∀ point,
            Measure.Measure.IsProbability
              (((Meaning.Safe.denoteOn body region).get safe).toFun point).val)).map
        fun held =>
          Meaning.Safe.promoteOn held.1 (Meaning.Safe.meaningOn_eq_get body region held.1 ▸ held.2)
  | _, _, .fix init body, region =>
      ((build? init region).andThen fun safe =>
          lifted (Meaning.Safe.FixHeld init body region safe)).map
        fun held => Meaning.Safe.fixOn held.1 held.2
  | _, _, .rankFix (state := state) (result := result) (grade := grade) order rank init body,
      region =>
      (both (build? rank Measure.Set.univ)
          (both (build? init region)
            (build? body
              ((region.extend (.arrow state (.thunk grade (.sum .unit result)))).extend state)))).map
        fun held => Meaning.Safe.rankFixOn order held.1 held.2.1 held.2.2
  | _, _, .foldM (element := element) (state := state) initial step rows, region =>
      (both (build? initial region)
          (both (build? step ((region.extend state).extend element)) (build? rows region))).map
        fun held => Meaning.Safe.foldM held.1 held.2.1 held.2.2
  | _, _, .normalizeTotal body, region => (build? body region).map Meaning.Safe.normalizeTotal
termination_by structural _ _ phrase => phrase

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.built {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (region : Meaning.Safe.Region context) (premise : (Meaning.Safe.build? phrase region).Premise) :
    Meaning.Safe phrase region :=
  (Meaning.Safe.build? phrase region).reconstruct premise

noncomputable def _root_.RePPL.Ch.Meaning.Safe.buildFixChild? {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {invariant : Meaning.Safe.Invariant state context}
    {region : Meaning.Safe.Region current}
    (scope : Meaning.Safe.FixScope state result context current) {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase current (.code grade ty))
    (own : Refinement.{0, 1} (Meaning.Safe phrase region))
    (opened : Refinement.{0, 1} (Meaning.Safe.fixRead phrase scope invariant region).Dom) :
    Refinement.{0, 1} (Meaning.Safe.fixChild scope phrase (Meaning.Safe.denoteOn phrase region)
      (Meaning.Safe.fixRead phrase scope invariant region)).Dom :=
  if omitted : scope.omits phrase = true then
    own.map fun safe =>
      Meaning.Safe.fixChild_of_structural scope phrase id id
        (by unfold Meaning.Safe.fixChildStructural; rw [omitted]; exact safe)
  else
    opened.map fun exists_ =>
      Meaning.Safe.fixChild_of_structural scope phrase id id
        (by
          unfold Meaning.Safe.fixChildStructural; rw [Bool.eq_false_iff.mpr omitted]; exact exists_)

@[trust_claim] noncomputable def _root_.RePPL.Ch.Meaning.Safe.buildFix? :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase current judgment) →
      (scope : Meaning.Safe.FixScope state result context current) →
      (outer : Meaning.Safe.Region context) →
      (region : Meaning.Safe.Region current) →
      (∀ point : region.space.Carrier, outer (scope.outer point.val)) →
      Refinement.{0, 1}
        (Meaning.Safe.fixRead phrase scope (Meaning.Safe.Invariant.anyState state outer) region).Dom
  | _, _, _, _, _, .force (.app (.var boundVar) value), scope, _, region, reach =>
      match Syntax.Core.Var.same? boundVar scope.again with
      | some again =>
          if omitted : scope.omits value = true then
            (Meaning.Safe.build? value region).map fun exists_ =>
              Meaning.Safe.fixRead_force
                (Syntax.Type.Ty.thunk.inj
                  (Syntax.Type.Ty.arrow.inj (congrArg Sigma.fst again.down)).2).2
                (Meaning.Safe.fixRead_app ⟨again.down, omitted,
                  (Syntax.Type.Ty.arrow.inj (congrArg Sigma.fst again.down)).1, exists_,
                  fun point => reach point⟩)
          else .unsupported
      | none => .unsupported
  | _, _, _, _, _, .bind (first := first) source body, scope, outer, region, reach =>
      (both
          (Meaning.Safe.buildFixChild? scope source (Meaning.Safe.build? source region)
            (buildFix? source scope outer region reach))
          (Meaning.Safe.buildFixChild? (scope.cons first) body
            (Meaning.Safe.build? body (region.extend first))
            (buildFix? body (scope.cons first) outer (region.extend first) fun point =>
              reach ⟨point.val.2, point.property⟩))).map
        fun held =>
          Meaning.Safe.fixRead_bind held.1 (region.extend first)
            (Meaning.Safe.measurable_of_forall
              fun (point : (QuasiBorel.Space.product region.space
                (Meaning.Space.Types.space first)).Carrier) =>
                  point.1.property)
            held.2 (fun _ point => Meaning.Safe.safe_of_forall _ point fun _ => point.property)
  | _, _, _, _, _, .sumCases (left := left) (right := right) scrutinee first second, scope, outer,
      region, reach =>
      if omitted : scope.omits scrutinee = true then
        ((Meaning.Safe.build? scrutinee region).andThen fun safe =>
            both
              (Meaning.Safe.buildFixChild? (scope.cons left) first
                (Meaning.Safe.build? first
                  (region.leftCases ((Meaning.Safe.denoteOn scrutinee region).get safe)))
                (buildFix? first (scope.cons left) outer
                  (region.leftCases ((Meaning.Safe.denoteOn scrutinee region).get safe))
                  fun point => reach ⟨point.val.2, point.property.1⟩))
              (Meaning.Safe.buildFixChild? (scope.cons right) second
                (Meaning.Safe.build? second
                  (region.rightCases ((Meaning.Safe.denoteOn scrutinee region).get safe)))
                (buildFix? second (scope.cons right) outer
                  (region.rightCases ((Meaning.Safe.denoteOn scrutinee region).get safe))
                  fun point => reach ⟨point.val.2, point.property.1⟩))).map
          fun held => Meaning.Safe.fixRead_sumCases omitted held.1 held.2.1 held.2.2
      else .unsupported
  | _, _, _, _, _, _, _, _, _, _ => .unsupported
termination_by structural _ _ _ _ _ phrase _ _ _ _ => phrase

@[trust_claim] noncomputable def _root_.RePPL.Ch.Meaning.Safe.buildFixHeld?
    {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    (init : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    (region : Meaning.Safe.Region context) (safe : Meaning.Safe init region) :
    Refinement.{0, 1} (Meaning.Safe.FixHeld init body region safe) :=
  (Meaning.Safe.buildFixChild? (Meaning.Safe.FixScope.root state result context) body
      (Meaning.Safe.build? body (Meaning.Safe.Invariant.anyState state region).body)
      (Meaning.Safe.buildFix? body (Meaning.Safe.FixScope.root state result context) region
        (Meaning.Safe.Invariant.anyState state region).body fun point => point.property)).map
    fun opened =>
      ⟨Meaning.Safe.Invariant.anyState state region,
        Meaning.Safe.Invariant.anyState_measurableOver region, fun point => point.property, opened⟩

private noncomputable def _root_.RePPL.Ch.Meaning.Safe.dischargeCheck {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) : Bool :=
  match judgment with
  | .args _ =>
      (Syntax.Core.Phrase.walk Meaning.FirstOrder.Buildable.reconstructibleAlgebra phrase).2
  | .val _ | .code _ _ => Meaning.FirstOrder.Buildable.reconstructible phrase

private def _root_.RePPL.Ch.Meaning.Safe.dischargeEvidence : Syntax.Core.Judgment → Prop
  | .code _ ty => Syntax.FirstOrder ty
  | .val _ | .args _ => True

private theorem _root_.RePPL.Ch.Meaning.Safe.dischargeFold {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) :
    Meaning.Safe.dischargeCheck phrase = true →
      Meaning.Safe.dischargeEvidence judgment →
      ∀ region, Nonempty (Meaning.Safe.build? phrase region).Premise := by
  refine Syntax.Core.Phrase.walk
    (motive := fun context judgment phrase =>
      Meaning.Safe.dischargeCheck phrase = true →
        Meaning.Safe.dischargeEvidence judgment →
        ∀ region : Meaning.Safe.Region context,
          Nonempty (Meaning.Safe.build? phrase region).Premise)
    ?_ phrase
  refine { var := fun {context} {ty} x buildable evidence region => by exact ⟨()⟩
           unit := fun {context} buildable evidence region => by exact ⟨()⟩
           atomEq := fun {context} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           indexEq := fun {context} {shape} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           indexArith := fun {context} {n m} op k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           literal := fun {context} {ty} form value buildable evidence region => by exact ⟨()⟩
           pair := fun {context} {left right} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           projectFirst := fun {context} {left right} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           projectSecond := fun {context} {left right} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           inl := fun {context} {left right} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           inr := fun {context} {left right} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           valueSumCases := fun {context} {left right result} k0 k1 k2 on_k0 on_k1 on_k2 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1.1 trivial region).elim fun first =>
               (on_k1 buildable.1.2 trivial _).elim fun second =>
                 (on_k2 buildable.2 trivial _).elim fun third => ⟨⟨first, PProd.mk second third⟩⟩
           lam := fun {context} {argument result} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial _
           app := fun {context} {argument result} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           ite := fun {context} {result} k0 k1 k2 on_k0 on_k1 on_k2 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1.1 trivial region).elim fun first =>
               (on_k1 buildable.1.2 trivial _).elim fun second =>
                 (on_k2 buildable.2 trivial _).elim fun third => ⟨⟨first, PProd.mk second third⟩⟩
           nullary := fun {context} {result} op buildable evidence region => by exact ⟨()⟩
           unary := fun {context} {argument result} op k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           binary := fun {context} {left right result} op k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           reduce := fun {context} {shape element} op numeric k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           tabulate := fun {context} {shape element} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial _
           tensorIndex := fun {context} {shape element} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           dotGeneral := fun {context} {lhsShape rhsShape outShape element} spec numeric valid k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩
           scatterAdd := fun {context} {targetShape updateShape element} numeric k0 k1 k2 on_k0 on_k1 on_k2 buildable evidence region => by
             change ((_ && _) && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1.1 trivial region).elim fun first =>
               (on_k1 buildable.1.2 trivial region).elim fun second =>
                 (on_k2 buildable.2 trivial region).elim fun third =>
                   ⟨PProd.mk first (PProd.mk second third)⟩
           argsNil := fun {context} buildable evidence region => by exact ⟨()⟩
           argsCons := fun {context} {ty types} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.2 trivial region).elim fun first =>
               (on_k1 buildable.1 trivial region).elim fun rest => ⟨PProd.mk first rest⟩
           ret := fun {context} {result} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           prim := fun {context} primitive k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           lift := fun {context} {result} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable evidence region
           bind := fun {context} {first result left right} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1.2 (Syntax.FirstOrder.of_isSome buildable.1.1) region).elim
               fun first => (on_k1 buildable.2 evidence _).elim fun rest => ⟨PProd.mk first rest⟩
           score := fun {context} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           sumCases := fun {context} {left right result grade} k0 k1 k2 on_k0 on_k1 on_k2 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1.1.2 trivial region).elim fun first =>
               (on_k1 buildable.1.2 evidence _).elim fun second =>
                 (on_k2 buildable.2 evidence _).elim fun third => ⟨⟨first, PProd.mk second third⟩⟩
           superpose := fun {context} {index result} key k0 on_k0 buildable evidence region => by
             exact on_k0 buildable evidence _
           mem := fun {context} {key result} k k0 on_k0 buildable evidence region => by
             exact (on_k0 buildable (Syntax.FirstOrder.memo_result evidence) _).elim fun body =>
               (Meaning.Space.Memo.MemoResult.plan_held k
                   (Syntax.FirstOrder.memo_result evidence)).elim
                 fun held => ⟨PProd.mk body held⟩
           memRec := fun {context} {key result rankTy} k order rank body on_rank on_body buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             have parts := buildable
             exact (on_body parts.2 (Syntax.FirstOrder.memo_result evidence) _).elim fun body =>
               ⟨⟨⟨parts.1⟩, ⟨⟨Syntax.FirstOrder.memo_result evidence⟩, body⟩⟩⟩
           vmap := fun {context} {shape argument result grade} k0 k1 on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1.2 trivial region).elim fun values =>
               (on_k1 buildable.2 (Syntax.FirstOrder.tensor_element evidence) _).elim fun body =>
                 ⟨⟨values, body⟩⟩
           thunk := fun {context} {grade result} k0 on_k0 buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           force := fun {context} {grade result} k0 on_k0 buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           promote := fun {context} {result} k0 on_k0 buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           fail := fun {context} {result} buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           fix := fun {context} {state result} k0 k1 on_k0 on_k1 buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           rankFix := fun {context} {state result rankTy grade} order k0 k1 k2 on_k0 on_k1 on_k2 buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           foldM := fun {context} {element state grade} k0 k1 k2 on_k0 on_k1 on_k2 buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           normalizeTotal := fun {context} {result} k0 on_k0 buildable evidence region => by
             exact (Bool.false_ne_true buildable).elim
           roll := fun {context} {children fields sort} k0 on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           unroll := fun {context} {children fields sort layer} k0 proof on_k0 buildable evidence region => by
             exact on_k0 buildable trivial region
           fold := fun {context} {children fields results sort result} k0 k1 proof on_k0 on_k1 buildable evidence region => by
             change (_ && _) = true at buildable
             simp only [Bool.and_eq_true] at buildable
             exact (on_k0 buildable.1 trivial region).elim fun first =>
               (on_k1 buildable.2 trivial region).elim fun second => ⟨PProd.mk first second⟩ }

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.dischargeReconstructible
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment)
    (buildable : Meaning.FirstOrder.Buildable.reconstructible phrase = true)
    (evidence : ResultEvidence judgment) (region : Meaning.Safe.Region context) :
    Nonempty (Meaning.Safe.build? phrase region).Premise := by
  cases judgment with
  | val ty => exact Meaning.Safe.dischargeFold phrase buildable evidence region
  | code grade ty => exact Meaning.Safe.dischargeFold phrase buildable evidence region
  | args types => exact evidence.elim

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.discharge {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (buildable : Meaning.FirstOrder.Buildable.Buildable phrase) (evidence : ResultEvidence judgment)
    (region : Meaning.Safe.Region context) : Nonempty (Meaning.Safe.build? phrase region).Premise :=
  Meaning.Safe.dischargeReconstructible phrase buildable.reconstructible evidence region

end Safe

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.build {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    (evidence : Meaning.FirstOrder.Buildable.ResultEvidence judgment)
    (buildable : Meaning.FirstOrder.Buildable.Buildable phrase := by rfl) :
    Meaning.Safe phrase Measure.Set.univ :=
  (Meaning.Safe.discharge phrase buildable evidence _).elim fun premise =>
    Meaning.Safe.built phrase _ premise

end RePPL.Ch.HigherOrder
