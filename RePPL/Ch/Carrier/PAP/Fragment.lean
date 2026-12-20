module
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

public import RePPL.Ch.Carrier.PAP
public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Syntax.Walk

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.PAP.Fragment

structure NumericPolicy where
  operator : {argument result : Syntax.Type.Ty} → Syntax.Core.UnaryOp argument result → Prop
  codeCase : {argument left right : Syntax.Type.Ty} → Syntax.Core.UnaryOp argument (.sum left right) → Prop

@[reducible] def NumericPolicy.semantic : NumericPolicy where
  operator := fun _ => True
  codeCase := fun _ => True

def fragmentAlgebra (policy : NumericPolicy) :
    Syntax.Core.Phrase.Algebra (fun _ _ _ => Prop × Prop) where
  var := fun _ => (True, True)
  unit := (False, True)
  atomEq := fun _ _ _ _ => (False, True)
  indexEq := fun _ _ _ _ => (False, True)
  indexArith := fun _ _ _ _ _ => (False, True)
  literal := fun form _ =>
    (match form with
      | .bool | .real _ => True
      | _ => False, True)
  pair := fun _ _ _ _ => (False, True)
  projectFirst := fun _ _ => (False, True)
  projectSecond := fun _ _ => (False, True)
  inl := fun _ _ => (False, True)
  inr := fun _ _ => (False, True)
  valueSumCases := fun scrutinee _ _ scrutineeStep leftStep rightStep =>
    (match scrutinee with
      | .unary op _ => policy.operator op ∧ scrutineeStep.2 ∧ leftStep.1 ∧ rightStep.1
      | _ => False, True)
  lam := fun _ _ => (False, True)
  app := fun _ _ _ _ => (False, True)
  ite := fun _ _ _ conditionStep leftStep rightStep =>
    (conditionStep.1 ∧ leftStep.1 ∧ rightStep.1, True)
  nullary := fun _ => (True, True)
  unary := fun op _ operandStep =>
    ((op.Numeric ∧ policy.operator op) ∧ operandStep.1, operandStep.1)
  binary := fun op _ _ leftStep rightStep =>
    (match op with
      | .natEq | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt => False
      | _ => leftStep.1 ∧ rightStep.1, True)
  reduce := fun _ _ _ _ => (False, True)
  tabulate := fun _ _ => (False, True)
  tensorIndex := fun _ _ _ _ => (False, True)
  dotGeneral := fun _ _ _ _ _ _ _ => (False, True)
  scatterAdd := fun _ _ _ _ _ _ _ => (False, True)
  roll := fun _ _ => (False, True)
  unroll := fun _ _ _ => (False, True)
  fold := fun _ _ _ _ _ => (False, True)
  argsNil := (False, True)
  argsCons := fun _ _ _ _ => (False, True)
  ret := fun _ valueStep => (valueStep.1, True)
  prim := fun _ _ _ => (False, True)
  lift := fun _ sourceStep => (sourceStep.1, True)
  bind := fun {_} {first} {_} {_} {_} _ _ sourceStep continuationStep =>
    (Nonempty (Scalar first) ∧ sourceStep.1 ∧ continuationStep.1, True)
  score := fun _ _ => (False, True)
  sumCases := fun scrutinee _ _ scrutineeStep leftStep rightStep =>
    (match scrutinee with
      | .unary op _ => policy.codeCase op ∧ scrutineeStep.2 ∧ leftStep.1 ∧ rightStep.1
      | _ => False, True)
  superpose := fun _ _ _ => (False, True)
  mem := fun _ _ _ => (False, True)
  memRec := fun _ _ _ _ _ _ => (False, True)
  vmap := fun _ _ _ _ => (False, True)
  thunk := fun _ _ => (False, True)
  force := fun _ _ => (False, True)
  promote := fun _ _ => (False, True)
  fail := (False, True)
  fix := fun _ _ _ _ => (False, True)
  rankFix := fun _ _ _ _ _ _ _ => (False, True)
  foldM := fun _ _ _ _ _ _ => (False, True)
  normalizeTotal := fun _ _ => (False, True)

noncomputable def _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith (policy : NumericPolicy)
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  (Syntax.Core.Phrase.walk (RePPL.Ch.Carrier.PAP.Fragment.fragmentAlgebra policy) phrase).1

@[trust_claim] abbrev _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragment {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  phrase.NumericFragmentWith NumericPolicy.semantic

def _root_.RePPL.Ch.Syntax.Core.Phrase.AtOperand
    (motive : ∀ {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment},
      Syntax.Core.Phrase context judgment → Prop) :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Prop
  | _, _, .unary _ operand => motive operand
  | _, _, _ => True

theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.operand {policy : NumericPolicy}
    {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    {op : Syntax.Core.UnaryOp argument result} {operand : context ⊢ argument} :
    (Syntax.Core.Phrase.unary op operand).NumericFragmentWith policy →
      operand.NumericFragmentWith policy :=
  fun fragment => fragment.2

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.unary_numeric
    {policy : NumericPolicy} {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    {op : Syntax.Core.UnaryOp argument result} {operand : context ⊢ argument} :
    (Syntax.Core.Phrase.unary op operand).NumericFragmentWith policy → op.Numeric :=
  fun fragment => fragment.1.1

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.binary_parts
    {policy : NumericPolicy} {context : Syntax.Core.Ctx} {left right result : Syntax.Type.Ty}
    {op : Syntax.Core.BinaryOp left right result} {leftOperand : context ⊢ left}
    {rightOperand : context ⊢ right} :
    (Syntax.Core.Phrase.binary op leftOperand rightOperand).NumericFragmentWith policy →
      leftOperand.NumericFragmentWith policy ∧ rightOperand.NumericFragmentWith policy := by
  cases op <;> first | exact False.elim | exact id

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.binary_numeric
    {policy : NumericPolicy} {context : Syntax.Core.Ctx} {left right result : Syntax.Type.Ty}
    {op : Syntax.Core.BinaryOp left right result} {leftOperand : context ⊢ left}
    {rightOperand : context ⊢ right} :
    (Syntax.Core.Phrase.binary op leftOperand rightOperand).NumericFragmentWith policy →
      op.Numeric := by
  cases op <;> first | exact False.elim | exact fun _ => trivial

private theorem unary_fragment {policy : NumericPolicy} {context context' : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} {op : Syntax.Core.UnaryOp argument result}
    {operand : context ⊢ argument} {operand' : context' ⊢ argument}
    (fragment : (Syntax.Core.Phrase.unary op operand).NumericFragmentWith policy)
    (operandIn : operand'.NumericFragmentWith policy) :
    (Syntax.Core.Phrase.unary op operand').NumericFragmentWith policy :=
  ⟨fragment.1, operandIn⟩

private theorem binary_fragment {policy : NumericPolicy} {context context' : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {op : Syntax.Core.BinaryOp left right result}
    {leftOperand : context ⊢ left} {rightOperand : context ⊢ right} {leftOperand' : context' ⊢ left}
    {rightOperand' : context' ⊢ right}
    (fragment : (Syntax.Core.Phrase.binary op leftOperand rightOperand).NumericFragmentWith policy)
    (leftIn : leftOperand'.NumericFragmentWith policy)
    (rightIn : rightOperand'.NumericFragmentWith policy) :
    (Syntax.Core.Phrase.binary op leftOperand' rightOperand').NumericFragmentWith policy := by
  cases op <;> first | exact fragment.elim | exact ⟨leftIn, rightIn⟩

def _root_.RePPL.Ch.Syntax.Core.Phrase.IsUnary :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Prop
  | _, _, .unary _ _ => True
  | _, _, _ => False

theorem valueSumCases_head {policy : NumericPolicy} {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {leftArm : Syntax.Core.Phrase (left :: context) (.val result)}
    {rightArm : Syntax.Core.Phrase (right :: context) (.val result)}
    (fragment : (Syntax.Core.Phrase.valueSumCases scrutinee leftArm rightArm).NumericFragmentWith
      policy) : scrutinee.IsUnary := by
  cases scrutinee <;> first | trivial | exact fragment.elim

theorem sumCases_head {policy : NumericPolicy} {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {leftArm : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {rightArm : Syntax.Core.Phrase (right :: context) (.code grade result)}
    (fragment : (Syntax.Core.Phrase.sumCases scrutinee leftArm rightArm).NumericFragmentWith
      policy) : scrutinee.IsUnary := by
  cases scrutinee <;> first | trivial | exact fragment.elim

private abbrev RenameFragment {policy : NumericPolicy} {source : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment) : Prop :=
  phrase.NumericFragmentWith policy →
    ∀ {target : Syntax.Core.Ctx} (rename : Syntax.Binding.Renaming source target),
      (phrase.rename rename).NumericFragmentWith policy

private theorem rename_fragment {policy : NumericPolicy} {source : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment) :
    RenameFragment (policy := policy) phrase ∧
      phrase.AtOperand (RenameFragment (policy := policy)) := by
  refine Syntax.Core.Phrase.walk
    (motive := fun _ _ phrase =>
      RenameFragment (policy := policy) phrase ∧
        phrase.AtOperand (RenameFragment (policy := policy)))
    ?_ phrase
  exact { var := fun _ => by
            refine ⟨?_, trivial⟩
            intro _ _ _
            trivial
          unit := ⟨False.elim, trivial⟩
          atomEq := fun _ _ _ _ => ⟨False.elim, trivial⟩
          indexEq := fun _ _ _ _ => ⟨False.elim, trivial⟩
          indexArith := fun _ _ _ _ _ => ⟨False.elim, trivial⟩
          literal := fun form _ => by
            refine ⟨?_, trivial⟩
            intro fragment _ _
            cases form <;> first | trivial | exact fragment.elim
          pair := fun _ _ _ _ => ⟨False.elim, trivial⟩
          projectFirst := fun _ _ => ⟨False.elim, trivial⟩
          projectSecond := fun _ _ => ⟨False.elim, trivial⟩
          inl := fun _ _ => ⟨False.elim, trivial⟩
          inr := fun _ _ => ⟨False.elim, trivial⟩
          valueSumCases := fun scrutinee _ _ scrutineeFragment leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ rename
            have head := valueSumCases_head fragment
            cases scrutinee with
            | unary _ operand =>
                obtain ⟨moves, operandIn, leftIn, rightIn⟩ := fragment
                exact ⟨moves, scrutineeFragment.2 operandIn rename,
                  leftFragment.1 leftIn rename.lift, rightFragment.1 rightIn rename.lift⟩
            | _ => cases head
          lam := fun _ _ => ⟨False.elim, trivial⟩
          app := fun _ _ _ _ => ⟨False.elim, trivial⟩
          ite := fun _ _ _ conditionFragment leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ rename
            exact ⟨conditionFragment.1 fragment.1 rename, leftFragment.1 fragment.2.1 rename,
              rightFragment.1 fragment.2.2 rename⟩
          nullary := fun _ => by
            refine ⟨?_, trivial⟩
            intro _ _ _
            trivial
          unary := fun op _ operandFragment => by
            refine ⟨?_, operandFragment.1⟩
            intro fragment _ rename
            exact unary_fragment fragment (operandFragment.1 fragment.operand rename)
          binary := fun op _ _ leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ rename
            exact binary_fragment fragment (leftFragment.1 fragment.binary_parts.1 rename)
              (rightFragment.1 fragment.binary_parts.2 rename)
          reduce := fun _ _ _ _ => ⟨False.elim, trivial⟩
          tabulate := fun _ _ => ⟨False.elim, trivial⟩
          tensorIndex := fun _ _ _ _ => ⟨False.elim, trivial⟩
          dotGeneral := fun _ _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          scatterAdd := fun _ _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          roll := fun _ _ => ⟨False.elim, trivial⟩
          unroll := fun _ _ _ => ⟨False.elim, trivial⟩
          fold := fun _ _ _ _ _ => ⟨False.elim, trivial⟩
          argsNil := ⟨False.elim, trivial⟩
          argsCons := fun _ _ _ _ => ⟨False.elim, trivial⟩
          ret := fun _ valueFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ rename
            exact valueFragment.1 fragment rename
          prim := fun _ _ _ => ⟨False.elim, trivial⟩
          lift := fun _ sourceFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ rename
            exact sourceFragment.1 fragment rename
          bind := fun _ _ sourceFragment continuationFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ rename
            exact ⟨fragment.1, sourceFragment.1 fragment.2.1 rename,
              continuationFragment.1 fragment.2.2 rename.lift⟩
          score := fun _ _ => ⟨False.elim, trivial⟩
          sumCases := fun scrutinee _ _ scrutineeFragment leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ rename
            have head := sumCases_head fragment
            cases scrutinee with
            | unary _ operand =>
                obtain ⟨moves, operandIn, leftIn, rightIn⟩ := fragment
                exact ⟨moves, scrutineeFragment.2 operandIn rename,
                  leftFragment.1 leftIn rename.lift, rightFragment.1 rightIn rename.lift⟩
            | _ => cases head
          superpose := fun _ _ _ => ⟨False.elim, trivial⟩
          mem := fun _ _ _ => ⟨False.elim, trivial⟩
          memRec := fun _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          vmap := fun _ _ _ _ => ⟨False.elim, trivial⟩
          thunk := fun _ _ => ⟨False.elim, trivial⟩
          force := fun _ _ => ⟨False.elim, trivial⟩
          promote := fun _ _ => ⟨False.elim, trivial⟩
          fail := ⟨False.elim, trivial⟩
          fix := fun _ _ _ _ => ⟨False.elim, trivial⟩
          rankFix := fun _ _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          foldM := fun _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          normalizeTotal := fun _ _ => ⟨False.elim, trivial⟩ }

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.rename
    {policy : NumericPolicy} {source : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase source judgment) :
    phrase.NumericFragmentWith policy →
      ∀ {target : Syntax.Core.Ctx} (rename : Syntax.Binding.Renaming source target),
        (phrase.rename rename).NumericFragmentWith policy :=
  (rename_fragment (policy := policy) phrase).1

private theorem lift_images {policy : NumericPolicy} {source target : Syntax.Core.Ctx}
    {bound : Syntax.Type.Ty} {substitution : Syntax.Binding.Substitution source target}
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      (substitution boundVar).NumericFragmentWith policy)
    {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: source) ty) :
    (substitution.lift (bound := bound) boundVar).NumericFragmentWith policy := by
  cases boundVar with
  | head => trivial
  | tail boundVar => exact Syntax.Core.Phrase.NumericFragmentWith.rename _ (images boundVar) _

private abbrev SubstFragment {policy : NumericPolicy} {source : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment) : Prop :=
  phrase.NumericFragmentWith policy →
    ∀ {target : Syntax.Core.Ctx} (substitution : Syntax.Binding.Substitution source target),
      (∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
          (substitution boundVar).NumericFragmentWith policy) →
        (phrase.subst substitution).NumericFragmentWith policy

private theorem subst_fragment {policy : NumericPolicy} {source : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment) :
    SubstFragment (policy := policy) phrase ∧
      phrase.AtOperand (SubstFragment (policy := policy)) := by
  refine Syntax.Core.Phrase.walk
    (motive := fun _ _ phrase =>
      SubstFragment (policy := policy) phrase ∧ phrase.AtOperand (SubstFragment (policy := policy)))
    ?_ phrase
  exact { var := fun boundVar => by
            refine ⟨?_, trivial⟩
            intro _ _ _ images
            exact images boundVar
          unit := ⟨False.elim, trivial⟩
          atomEq := fun _ _ _ _ => ⟨False.elim, trivial⟩
          indexEq := fun _ _ _ _ => ⟨False.elim, trivial⟩
          indexArith := fun _ _ _ _ _ => ⟨False.elim, trivial⟩
          literal := fun form _ => by
            refine ⟨?_, trivial⟩
            intro fragment _ _ _
            cases form <;> first | trivial | exact fragment.elim
          pair := fun _ _ _ _ => ⟨False.elim, trivial⟩
          projectFirst := fun _ _ => ⟨False.elim, trivial⟩
          projectSecond := fun _ _ => ⟨False.elim, trivial⟩
          inl := fun _ _ => ⟨False.elim, trivial⟩
          inr := fun _ _ => ⟨False.elim, trivial⟩
          valueSumCases := fun scrutinee _ _ scrutineeFragment leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ substitution images
            have head := valueSumCases_head fragment
            cases scrutinee with
            | unary _ operand =>
                obtain ⟨moves, operandIn, leftIn, rightIn⟩ := fragment
                exact ⟨moves, scrutineeFragment.2 operandIn substitution images,
                  leftFragment.1 leftIn substitution.lift
                    (fun boundVar => lift_images images boundVar),
                  rightFragment.1 rightIn substitution.lift
                    (fun boundVar => lift_images images boundVar)⟩
            | _ => cases head
          lam := fun _ _ => ⟨False.elim, trivial⟩
          app := fun _ _ _ _ => ⟨False.elim, trivial⟩
          ite := fun _ _ _ conditionFragment leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ substitution images
            exact ⟨conditionFragment.1 fragment.1 substitution images,
              leftFragment.1 fragment.2.1 substitution images,
              rightFragment.1 fragment.2.2 substitution images⟩
          nullary := fun _ => by
            refine ⟨?_, trivial⟩
            intro _ _ _ _
            trivial
          unary := fun op _ operandFragment => by
            refine ⟨?_, operandFragment.1⟩
            intro fragment _ substitution images
            exact unary_fragment fragment (operandFragment.1 fragment.operand substitution images)
          binary := fun op _ _ leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ substitution images
            exact binary_fragment fragment
              (leftFragment.1 fragment.binary_parts.1 substitution images)
              (rightFragment.1 fragment.binary_parts.2 substitution images)
          reduce := fun _ _ _ _ => ⟨False.elim, trivial⟩
          tabulate := fun _ _ => ⟨False.elim, trivial⟩
          tensorIndex := fun _ _ _ _ => ⟨False.elim, trivial⟩
          dotGeneral := fun _ _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          scatterAdd := fun _ _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          roll := fun _ _ => ⟨False.elim, trivial⟩
          unroll := fun _ _ _ => ⟨False.elim, trivial⟩
          fold := fun _ _ _ _ _ => ⟨False.elim, trivial⟩
          argsNil := ⟨False.elim, trivial⟩
          argsCons := fun _ _ _ _ => ⟨False.elim, trivial⟩
          ret := fun _ valueFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ substitution images
            exact valueFragment.1 fragment substitution images
          prim := fun _ _ _ => ⟨False.elim, trivial⟩
          lift := fun _ sourceFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ substitution images
            exact sourceFragment.1 fragment substitution images
          bind := fun _ _ sourceFragment continuationFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ substitution images
            exact ⟨fragment.1, sourceFragment.1 fragment.2.1 substitution images,
              continuationFragment.1 fragment.2.2 substitution.lift
                (fun boundVar => lift_images images boundVar)⟩
          score := fun _ _ => ⟨False.elim, trivial⟩
          sumCases := fun scrutinee _ _ scrutineeFragment leftFragment rightFragment => by
            refine ⟨?_, trivial⟩
            intro fragment _ substitution images
            have head := sumCases_head fragment
            cases scrutinee with
            | unary _ operand =>
                obtain ⟨moves, operandIn, leftIn, rightIn⟩ := fragment
                exact ⟨moves, scrutineeFragment.2 operandIn substitution images,
                  leftFragment.1 leftIn substitution.lift
                    (fun boundVar => lift_images images boundVar),
                  rightFragment.1 rightIn substitution.lift
                    (fun boundVar => lift_images images boundVar)⟩
            | _ => cases head
          superpose := fun _ _ _ => ⟨False.elim, trivial⟩
          mem := fun _ _ _ => ⟨False.elim, trivial⟩
          memRec := fun _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          vmap := fun _ _ _ _ => ⟨False.elim, trivial⟩
          thunk := fun _ _ => ⟨False.elim, trivial⟩
          force := fun _ _ => ⟨False.elim, trivial⟩
          promote := fun _ _ => ⟨False.elim, trivial⟩
          fail := ⟨False.elim, trivial⟩
          fix := fun _ _ _ _ => ⟨False.elim, trivial⟩
          rankFix := fun _ _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          foldM := fun _ _ _ _ _ _ => ⟨False.elim, trivial⟩
          normalizeTotal := fun _ _ => ⟨False.elim, trivial⟩ }

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.subst
    {policy : NumericPolicy} {source : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase source judgment) :
    phrase.NumericFragmentWith policy →
      ∀ {target : Syntax.Core.Ctx} (substitution : Syntax.Binding.Substitution source target),
        (∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
            (substitution boundVar).NumericFragmentWith policy) →
          (phrase.subst substitution).NumericFragmentWith policy :=
  (subst_fragment (policy := policy) phrase).1

structure NumericPolicy.Implies (first second : NumericPolicy) : Prop where
  operator : ∀ {argument result : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp argument result),
    first.operator op → second.operator op
  codeCase : ∀ {argument left right : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp argument (.sum left right)),
    first.codeCase op → second.codeCase op

private abbrev MapFragment (first second : NumericPolicy) {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  phrase.NumericFragmentWith first → phrase.NumericFragmentWith second

private theorem map_fragment {first second : NumericPolicy} (implies : first.Implies second)
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) :
    MapFragment first second phrase ∧ phrase.AtOperand (MapFragment first second) := by
  refine Syntax.Core.Phrase.walk
    (motive := fun _ _ phrase =>
      MapFragment first second phrase ∧ phrase.AtOperand (MapFragment first second))
    ?_ phrase
  exact { var := fun _ => by exact ⟨fun _ => trivial, trivial⟩
          unit := by exact ⟨fun fragment => fragment.elim, trivial⟩
          atomEq := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          indexEq := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          indexArith := fun _ _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          literal := fun form _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            cases form <;> first | trivial | exact fragment.elim
          pair := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          projectFirst := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          projectSecond := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          inl := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          inr := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          valueSumCases := fun scrutinee _ _ scrutineeMap leftMap rightMap => by
            refine ⟨?_, trivial⟩
            intro fragment
            have head := valueSumCases_head fragment
            cases scrutinee with
            | unary op operand =>
                exact ⟨implies.operator op fragment.1, scrutineeMap.2 fragment.2.1,
                  leftMap.1 fragment.2.2.1, rightMap.1 fragment.2.2.2⟩
            | _ => cases head
          lam := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          app := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          ite := fun _ _ _ conditionMap leftMap rightMap => by
            exact ⟨fun fragment =>
                ⟨conditionMap.1 fragment.1, leftMap.1 fragment.2.1, rightMap.1 fragment.2.2⟩,
              trivial⟩
          nullary := fun _ => by exact ⟨fun _ => trivial, trivial⟩
          unary := fun op _ operandMap => by
            exact ⟨fun fragment =>
                ⟨⟨fragment.1.1, implies.operator op fragment.1.2⟩, operandMap.1 fragment.2⟩,
              operandMap.1⟩
          binary := fun op _ _ leftMap rightMap => by
            refine ⟨?_, trivial⟩
            intro fragment
            cases op <;>
              first
                | exact fragment.elim
                | exact ⟨leftMap.1 fragment.1, rightMap.1 fragment.2⟩
          reduce := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          tabulate := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          tensorIndex := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          dotGeneral := fun _ _ _ _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          scatterAdd := fun _ _ _ _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          roll := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          unroll := fun _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          fold := fun _ _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          argsNil := by exact ⟨fun fragment => fragment.elim, trivial⟩
          argsCons := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          ret := fun _ valueMap => by exact ⟨valueMap.1, trivial⟩
          prim := fun _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          lift := fun _ sourceMap => by exact ⟨sourceMap.1, trivial⟩
          bind := fun _ _ sourceMap continuationMap => by
            exact ⟨fun fragment =>
                ⟨fragment.1, sourceMap.1 fragment.2.1, continuationMap.1 fragment.2.2⟩,
              trivial⟩
          score := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          sumCases := fun scrutinee _ _ scrutineeMap leftMap rightMap => by
            refine ⟨?_, trivial⟩
            intro fragment
            have head := sumCases_head fragment
            cases scrutinee with
            | unary op operand =>
                exact ⟨implies.codeCase op fragment.1, scrutineeMap.2 fragment.2.1,
                  leftMap.1 fragment.2.2.1, rightMap.1 fragment.2.2.2⟩
            | _ => cases head
          superpose := fun _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          mem := fun _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          memRec := fun _ _ _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          vmap := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          thunk := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          force := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          promote := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          fail := by exact ⟨fun fragment => fragment.elim, trivial⟩
          fix := fun _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          rankFix := fun _ _ _ _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          foldM := fun _ _ _ _ _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩
          normalizeTotal := fun _ _ => by exact ⟨fun fragment => fragment.elim, trivial⟩ }

theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.map {first second : NumericPolicy}
    (implies : first.Implies second) {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) :
    phrase.NumericFragmentWith first → phrase.NumericFragmentWith second :=
  (map_fragment implies phrase).1

theorem _root_.RePPL.Ch.Syntax.Core.Phrase.NumericFragmentWith.semantic {policy : NumericPolicy}
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase context judgment} (fragment : phrase.NumericFragmentWith policy) :
    phrase.NumericFragment :=
  Syntax.Core.Phrase.NumericFragmentWith.map ⟨fun _ _ => trivial, fun _ _ => trivial⟩ phrase
    fragment

end RePPL.Ch.Carrier.PAP.Fragment
