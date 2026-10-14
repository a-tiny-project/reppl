import RePPL.Ch.Retry
import RePPL.Ch.Finite.Integral.Bind
import RePPL.Ch.Finite.Sound.Enumerate
import RePPL.Ch.Finite.Sound.Value
import RePPL.Ch.Finite.View
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # The term table of a bounded retry

`Code.retry attempt count` runs at most `count` attempts, each drawn afresh
from the same table of outcomes, and answers with the first acceptance or with a
left unit once every attempt has rejected. When the attempt has a term table,
so does the retry, and it is a function of that table alone: `retryWithin`. The
guarded loop keeps only the accepted part, `acceptedWithin`, a sub-probability
over the payload whose missing mass is the mass of the exhausted outcome.

`retry` reaches its later attempts through a renaming, since each one sits under
the two binders of the attempt before it. So the table has to commute with
renaming first (`table?_rename`). The term evaluator reads a value only where
the checker accepts it, so the checker has to commute with renaming too: a
renamed value checked in an environment is the value checked in the
environment pulled back, with the certificates pulled back alongside
(`check_rename`). The draw fragment's `uniformBindTable?` reads syntax, and a
renaming lifted past the draw keeps the syntax it reads.

The retry reads each outcome through the checker, which accepts a value of a
tabular payload type at the trusted certificate a table's rows carry
(`Cert.full_trusted`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Problib.Real

/-! ### Certificates under renaming -/

/-- Assemble an environment's certificates from one per typed variable. -/
def EnvCert.tabulate : {context : Ctx} → ({ty : Ty} → Var context ty → Cert ty) →
    EnvCert context
  | [], _ => ()
  | _ :: _, certs => (certs .head, EnvCert.tabulate fun boundVar => certs (.tail boundVar))

theorem Var.cert_tabulate : {context : Ctx} → {ty : Ty} → (boundVar : Var context ty) →
    (certs : {ty : Ty} → Var context ty → Cert ty) →
    Var.cert boundVar (EnvCert.tabulate certs) = certs boundVar
  | _ :: _, _, .head, _ => rfl
  | _ :: _, _, .tail boundVar, certs => Var.cert_tabulate boundVar fun other => certs (.tail other)

/-- Certificates are determined by what each variable reads. -/
theorem EnvCert.ext : {context : Ctx} → (left right : EnvCert context) →
    (∀ {ty : Ty} (boundVar : Var context ty), Var.cert boundVar left = Var.cert boundVar right) →
    left = right
  | [], (), (), _ => rfl
  | _ :: _, left, right, same =>
      Prod.ext (same .head) (EnvCert.ext left.2 right.2 fun boundVar => same (.tail boundVar))

/-- Pull certificates back along a renaming, as `Renaming.eval` pulls back an
environment. -/
def certOf {source target : Ctx} (rename : Renaming source target) (certs : EnvCert target) :
    EnvCert source :=
  EnvCert.tabulate fun boundVar => Var.cert (rename boundVar) certs

theorem cert_certOf {source target : Ctx} {ty : Ty} (rename : Renaming source target)
    (certs : EnvCert target) (boundVar : Var source ty) :
    Var.cert boundVar (certOf rename certs) = Var.cert (rename boundVar) certs :=
  Var.cert_tabulate boundVar _

@[simp] theorem certOf_lift {source target : Ctx} {bound : Ty} (rename : Renaming source target)
    (cert : Cert bound) (certs : EnvCert target) :
    certOf (rename.lift (bound := bound)) (cert, certs) = (cert, certOf rename certs) := by
  apply EnvCert.ext
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      rw [cert_certOf]
      exact (cert_certOf rename certs boundVar).symm

/-- Trusted certificates pull back to trusted certificates. -/
theorem certOf_trusted {source target : Ctx} (rename : Renaming source target) :
    certOf rename (EnvCert.trusted target) = EnvCert.trusted source := by
  apply EnvCert.ext
  intro ty boundVar
  rw [cert_certOf, Var.cert_trusted, Var.cert_trusted]

/-! ### The checker under renaming -/

/-- At values and argument tuples: checking a renamed phrase is checking the
phrase in the pulled-back environment, at the pulled-back certificates. Code
carries no obligation, because the checker reads no code. -/
def CheckRenames {source : Ctx} : {judgment : Judgment} → Phrase source judgment → Prop
  | .val _, phrase =>
      ∀ {target : Ctx} (rename : Renaming source target) (renamed : Pure (phrase.rename rename))
        (environment : Env base target) (certs : EnvCert target),
        check (phrase.rename rename) renamed environment certs =
          check phrase ((Phrase.admitted_rename phrase rename).symm.trans renamed)
            (rename.eval base environment) (certOf rename certs)
  | .args _, phrase =>
      ∀ {target : Ctx} (rename : Renaming source target) (renamed : Pure (phrase.rename rename))
        (environment : Env base target) (certs : EnvCert target),
        check (phrase.rename rename) renamed environment certs =
          check phrase ((Phrase.admitted_rename phrase rename).symm.trans renamed)
            (rename.eval base environment) (certOf rename certs)
  | .code _ _, _ => True

private theorem eval_renamed {source target : Ctx} {ty : Ty} (phrase : Phrase source (.val ty))
    (rename : Renaming source target) (renamed : Pure (phrase.rename rename))
    (environment : Env base target) :
    (phrase.rename rename).eval base renamed environment =
      phrase.eval base ((Phrase.admitted_rename phrase rename).symm.trans renamed)
        (rename.eval base environment) :=
  congrFun (Phrase.eval_rename base phrase rename renamed) environment

theorem check_rename_step {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    CheckRenames phrase := by
  induction phrase with
  | var boundVar =>
      intro target rename renamed environment certs
      simp only [Phrase.rename, check, cert_certOf]
  | valueSumCases scrutinee left right scrutineeIH leftIH rightIH =>
      intro target rename renamed environment certs
      have scrutineeIH := @scrutineeIH
      have leftIH := @leftIH
      have rightIH := @rightIH
      simp only [CheckRenames] at scrutineeIH leftIH rightIH
      simp only [Phrase.rename, check, scrutineeIH, eval_renamed]
      cases scrutinee.eval base _ (rename.eval base environment) <;>
        simp only [leftIH, rightIH, Renaming.eval_lift, certOf_lift]
  | lam body bodyIH =>
      intro target rename renamed environment certs
      have bodyIH := @bodyIH
      simp only [CheckRenames] at bodyIH
      simp only [Phrase.rename, check, bodyIH, Renaming.eval_lift, certOf_lift]
  | tabulate body bodyIH =>
      intro target rename renamed environment certs
      simp only [Phrase.rename, check, bodyIH rename.lift renamed, Renaming.eval_lift, certOf_lift]
  | unary op child childIH =>
      intro target rename renamed environment certs
      simp only [Phrase.rename, check, childIH rename renamed, eval_renamed child rename renamed]
  | listView child childIH =>
      intro target rename renamed environment certs
      simp only [Phrase.rename, check, childIH rename renamed]
  | reduce op numeric tensor tensorIH =>
      intro target rename renamed environment certs
      simp only [Phrase.rename, check, tensorIH rename renamed, eval_renamed tensor rename renamed]
  | thunk => intro _ _ renamed; exact absurd renamed Bool.false_ne_true
  | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose | mem | vmap
  | force | recur => trivial
  | _ =>
      intro target rename renamed environment certs
      try simp only [CheckRenames] at *
      simp only [Phrase.rename, check, eval_renamed, *]

/-- A renamed value checks as the value checks in the pulled-back environment. -/
@[trust_claim] theorem check_rename {source target : Ctx} {ty : Ty} (value : source ⊢ ty)
    (rename : Renaming source target) (renamed : Pure (value.rename rename)) (pure : Pure value)
    (environment : Env base target) (certs : EnvCert target) :
    check (value.rename rename) renamed environment certs =
      check value pure (rename.eval base environment) (certOf rename certs) :=
  check_rename_step value rename renamed environment certs

/-- Renaming changes no operation, so it keeps a phrase comparison free. -/
@[trust_claim] theorem comparisonFree_rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (rename : Renaming source target) :
    (phrase.rename rename).comparisonFree = phrase.comparisonFree := by
  induction phrase generalizing target <;>
    simp only [Phrase.rename, Phrase.comparisonFree, *]

/-- The checker accepts a renamed value exactly where it accepts the value in
the pulled-back environment. -/
@[trust_claim] theorem accepts_rename {source target : Ctx} {ty : Ty} (value : source ⊢ ty)
    (rename : Renaming source target) (renamed : Pure (value.rename rename)) (pure : Pure value)
    (environment : Env base target) :
    accepts (value.rename rename) renamed environment =
      accepts value pure (rename.eval base environment) := by
  unfold accepts
  rw [check_rename value rename renamed pure environment, certOf_trusted,
    eval_renamed value rename renamed environment, comparisonFree_rename]

/-- A value of a tabular type is accepted in full at the trusted certificate. -/
@[trust_claim] theorem Cert.full_trusted : (ty : Ty) → tabular ty = true → (value : ty.denote base) →
    Cert.full ty value (Cert.trusted ty) = true
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .real, _, _ | .nnreal, _, _
  | .positive, _, _ | .unitInterval, _, _ | .index _, _, _ | .thunk _ _, _, _ => by
      simp only [Cert.full]
  | .arrow argument result, finite, function => by
      simp only [tabular, Bool.and_eq_true] at finite
      obtain ⟨keyed, resultFinite⟩ := finite
      simp only [Cert.full, Cert.trusted]
      cases inferred : Key.infer argument with
      | none => simp [inferred] at keyed
      | some key =>
          simp only [inferred] at keyed ⊢
          cases listed : enumerate key.countable with
          | none => simp [listed] at keyed
          | some keys =>
              exact List.all_eq_true.mpr fun point _ =>
                Cert.full_trusted result resultFinite (function point)
  | .product left right, finite, value => by
      simp only [tabular, Bool.and_eq_true] at finite
      simp only [Cert.full, Cert.trusted, Bool.and_eq_true]
      exact ⟨Cert.full_trusted left finite.1 value.1, Cert.full_trusted right finite.2 value.2⟩
  | .sum left right, finite, value => by
      simp only [tabular, Bool.and_eq_true] at finite
      cases value with
      | inl value => exact Cert.full_trusted left finite.1 value
      | inr value => exact Cert.full_trusted right finite.2 value
  | .tensor _ element, finite, value => by
      simp only [Cert.full, Cert.trusted, Bool.or_eq_true, Bool.not_eq_true']
      exact Or.inr (List.all_eq_true.mpr fun index _ =>
        Cert.full_trusted element finite (value index))
  | .list element, finite, values => by
      simp only [Cert.full, Cert.trusted, Bool.or_eq_true, Bool.not_eq_true']
      refine Or.inr ?_
      induction values with
      | nil => rfl
      | cons head tail induction =>
          simp only [Cert.fullList, List.headD_nil, List.tail_nil, Bool.and_eq_true]
          exact ⟨Cert.full_trusted element finite head, induction⟩

/-! ### The table under renaming -/

/-- A leaf of the draw fragment reads the same under a renamed environment. -/
theorem uniformLeaf_rename {context target : Ctx} {ty : Ty} (rename : Renaming context target)
    (environment : Env base target) (leaf : (context, 𝕀) ⊢ ty) :
    uniformLeaf environment (leaf.rename rename.lift) =
      uniformLeaf (rename.eval base environment) leaf := by
  unfold uniformLeaf
  rw [dropHead?_rename]
  cases dropHead? leaf with
  | none => rfl
  | some value =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      by_cases pure : Pure value
      · have renamedPure : Pure (value.rename rename) :=
          (Phrase.admitted_rename value rename).trans pure
        rw [dite_eq_left renamedPure, dite_eq_left pure,
          accepts_rename value rename renamedPure pure, eval_renamed value rename renamedPure]
      · have renamedImpure : ¬Pure (value.rename rename) :=
          fun renamedPure => pure ((Phrase.admitted_rename value rename).symm.trans renamedPure)
        rw [dite_eq_right renamedImpure, dite_eq_right pure]

/-- The split the draw fragment refines at is unchanged by a renaming lifted
past the draw, when its draw-free operands are read in the renamed environment. -/
theorem headSplit?_rename {context target : Ctx} (rename : Renaming context target)
    (environment : Env base target) (condition : (context, 𝕀) ⊢ 𝔹) :
    headSplit? (uniformLeaf environment) (condition.rename rename.lift) =
      headSplit? (uniformLeaf (rename.eval base environment)) condition := by
  cases condition <;> try rfl
  rename_i left right op
  cases op
  case intervalLt =>
    cases left <;> try rfl
    case var boundVar =>
      cases boundVar <;> cases right <;> rfl
  case realLt =>
    simp only [Phrase.rename, headSplit?, drawScale?_rename]
    cases drawScale? left <;> cases drawScale? right <;>
      simp only [Option.map_none, Option.map_some, uniformLeaf_rename]
  -- `headSplit?` reads no other comparison, so both sides fall to its last arm.
  all_goals rfl

/-- A decoder leaf reads the same under a renaming lifted past the draw. -/
theorem decoderLeaf_rename {context target : Ctx} {ty : Ty} (rename : Renaming context target)
    (environment : Env base target) (value : (context, 𝕀) ⊢ ty) (lower upper : Term) :
    decoderLeaf (value.rename rename.lift) (uniformLeaf environment) lower upper =
      decoderLeaf value (uniformLeaf (rename.eval base environment)) lower upper := by
  simp only [decoderLeaf, uniformLeaf_rename]

/-- The draw fragment's decoder reads a value the same under a renaming lifted
past the draw. -/
theorem uniformValueTable?_rename {context target : Ctx} {ty : Ty}
    (rename : Renaming context target) (environment : Env base target)
    (value : (context, 𝕀) ⊢ ty) (lower upper : Term) :
    uniformValueTable? (value.rename rename.lift) (uniformLeaf environment) lower upper =
      uniformValueTable? value (uniformLeaf (rename.eval base environment)) lower upper := by
  cases value with
  | ite condition left right =>
      have below := uniformValueTable?_rename rename environment left
      have above := uniformValueTable?_rename rename environment right
      have leaf := decoderLeaf_rename rename environment (Phrase.ite condition left right)
      simp only [Phrase.rename] at leaf
      simp only [Phrase.rename, uniformValueTable?_ite, headSplit?_rename, below, above, leaf]
  | _ => exact decoderLeaf_rename rename environment _ lower upper

/-- A returned value the draw fragment reads through its decoder on both sides
reads the same under a renaming. -/
private theorem uniformBindTable?_decoded {context target : Ctx} {result : Ty}
    (rename : Renaming context target) (environment : Env base target)
    (value : (context, 𝕀) ⊢ result)
    (renamed : uniformBindTable?
        ((Phrase.prim .uniform .argsNil : context ⊢ Prob _).rename rename)
        ((Code.ret value).rename rename.lift) environment =
      uniformValueTable? (value.rename rename.lift) (uniformLeaf environment) (.rat 0) (.rat 1))
    (original : uniformBindTable? (Phrase.prim .uniform .argsNil : context ⊢ Prob _)
        (Code.ret value) (rename.eval base environment) =
      uniformValueTable? value (uniformLeaf (rename.eval base environment)) (.rat 0) (.rat 1)) :
    uniformBindTable? ((Phrase.prim .uniform .argsNil : context ⊢ Prob _).rename rename)
        ((Code.ret value).rename rename.lift) environment =
      uniformBindTable? (Phrase.prim .uniform .argsNil : context ⊢ Prob _) (Code.ret value)
        (rename.eval base environment) := by
  rw [renamed, original, uniformValueTable?_rename]

/-- The draw fragment's bind reads the same under a renaming. -/
@[trust_claim] theorem uniformBindTable?_rename {context target : Ctx} {left right : Grade} {first result : Ty}
    (rename : Renaming context target) (environment : Env base target)
    (source : Code context left first) (body : Code (first :: context) right result) :
    uniformBindTable? (source.rename rename) (body.rename rename.lift) environment =
      uniformBindTable? source body (rename.eval base environment) := by
  cases source <;> try rfl
  case prim primitive arguments =>
    cases primitive <;> try rfl
    cases arguments
    cases body <;> try rfl
    case ret value =>
      cases result
      case bool =>
        cases value
        case binary below above op =>
          cases op
          case intervalLt =>
            cases below
            case var boundVar =>
              cases boundVar
              case head =>
                cases above
                case interval literal => rfl
                all_goals exact uniformBindTable?_decoded rename environment _ rfl rfl
              all_goals exact uniformBindTable?_decoded rename environment _ rfl rfl
            all_goals exact uniformBindTable?_decoded rename environment _ rfl rfl
          all_goals exact uniformBindTable?_decoded rename environment _ rfl rfl
        all_goals exact uniformBindTable?_decoded rename environment _ rfl rfl
      all_goals exact uniformBindTable?_decoded rename environment _ rfl rfl

/-- A guarded read commutes with renaming: the renamed value is read where the
value is read in the pulled-back environment, and reads the same, when the two
continuations agree. -/
private theorem guarded_rename {source target : Ctx} {ty : Ty} {γ : Type}
    (value : source ⊢ ty) (rename : Renaming source target) (environment : Env base target)
    (renamedAnswer answer : ty.denote base → Option γ)
    (agree : ∀ read, renamedAnswer read = answer read) :
    (if readable : Pure (value.rename rename) then
        if accepts (value.rename rename) readable environment then
          renamedAnswer ((value.rename rename).eval base readable environment)
        else none
      else none) =
      (if readable : Pure value then
        if accepts value readable (rename.eval base environment) then
          answer (value.eval base readable (rename.eval base environment))
        else none
      else none) := by
  by_cases pure : Pure value
  · have renamedPure : Pure (value.rename rename) := (Phrase.admitted_rename value rename).trans pure
    rw [dite_eq_left renamedPure, dite_eq_left pure, accepts_rename value rename renamedPure pure,
      eval_renamed value rename renamedPure, agree]
  · have renamedImpure : ¬Pure (value.rename rename) :=
      fun renamedPure => pure ((Phrase.admitted_rename value rename).symm.trans renamedPure)
    rw [dite_eq_right renamedImpure, dite_eq_right pure]

/-- The call's table commutes with renaming: the view reads a renamed phrase
exactly where it reads the phrase, and a renamed call is the call at the
renamed weights. -/
theorem categoricalCall?_rename {source target : Ctx} {grade : Grade} {result : Ty}
    (phrase : Code source grade result) (rename : Renaming source target)
    (environment : Env base target) :
    categoricalCall? (phrase.rename rename) environment =
      categoricalCall? phrase (rename.eval base environment) := by
  cases called : Distributions.Categorical.call? phrase with
  | none =>
      have missed : Distributions.Categorical.call? (phrase.rename rename) = none := by
        have same := Distributions.Categorical.call?_rename_isSome rename phrase
        rw [called] at same
        cases renamed : Distributions.Categorical.call? (phrase.rename rename) with
        | none => rfl
        | some _ =>
            rw [renamed] at same
            cases same
      rw [categoricalCall?_of_miss _ _ missed, categoricalCall?_of_miss _ _ called]
  | some call =>
      obtain ⟨count, nonzero, weights, sameJudgment, same⟩ := call
      cases sameJudgment
      obtain rfl := eq_of_heq same
      haveI := nonzero
      rw [Distributions.Categorical.code_rename, categoricalCall?_code, categoricalCall?_code]
      exact guarded_rename weights rename environment (categoricalTable? count)
        (categoricalTable? count) fun _ => rfl

/-- The term table commutes with renaming: a renamed phrase in an environment
has the table the phrase has in the environment pulled back. -/
@[trust_claim] theorem table?_rename {source : Ctx} {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (rename : Renaming source target) (environment : Env base target),
      table? (phrase.rename rename) environment =
        table? phrase (rename.eval base environment) := by
  induction phrase with
  | ret value =>
      intro _ rename environment
      exact guarded_rename value rename environment (fun read => some (Table.dirac read))
        (fun read => some (Table.dirac read)) fun _ => rfl
  | realFn function argument =>
      intro _ rename environment
      exact guarded_rename argument rename environment
        (fun read => some (Table.dirac (RealFunction.term function read)))
        (fun read => some (Table.dirac (RealFunction.term function read))) fun _ => rfl
  | score weight =>
      intro _ rename environment
      exact guarded_rename weight rename environment
        (fun read => some ((Table.dirac ()).scale read))
        (fun read => some ((Table.dirac ()).scale read)) fun _ => rfl
  | lift body bodyIH =>
      intro _ rename environment
      exact bodyIH rename environment
  | normalize body bodyIH =>
      intro _ rename environment
      simp only [Phrase.rename, table?, bodyIH]
  | bind first body firstIH bodyIH =>
      intro _ rename environment
      simp only [Phrase.rename]
      rw [table?_bind, table?_bind]
      have both : ∀ {table : Type} {composed composed' called called' : Option table},
          composed = composed' → called = called' → composed.or called = composed'.or called' := by
        intro _ _ _ _ _ composed called
        rw [composed, called]
      refine both ?_ (categoricalCall?_rename (Code.bind first body) rename environment)
      simp only [composedTable?, firstIH, bodyIH, Renaming.eval_lift]
      cases (table? first (rename.eval base environment) : Option _) with
      | some _ => rfl
      | none => exact uniformBindTable?_rename rename environment first body
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro _ rename environment
      exact guarded_rename scrutinee rename environment
        (fun read => match read with
          | .inl value => table? (left.rename rename.lift) (value, environment)
          | .inr value => table? (right.rename rename.lift) (value, environment))
        (fun read => match read with
          | .inl value => table? left (value, rename.eval base environment)
          | .inr value => table? right (value, rename.eval base environment))
        fun read => by cases read <;> simp only [leftIH, rightIH, Renaming.eval_lift]
  | superpose _ body bodyIH =>
      intro _ rename environment
      simp only [Phrase.rename, table?, bodyIH, Renaming.eval_lift]
  | vmap values body _ bodyIH =>
      intro _ rename environment
      exact guarded_rename values rename environment
        (fun tensor => Shape.product tableReturn tableBind _ fun index =>
          (table? (body.rename rename.lift) (tensor index, environment) : Option _))
        (fun tensor => Shape.product tableReturn tableBind _ fun index =>
          (table? body (tensor index, rename.eval base environment) : Option _))
        fun read => by simp only [bodyIH, Renaming.eval_lift]
  | prim primitive arguments _ =>
      intro _ rename environment
      cases primitive with
      | uniform => rfl
      | categorical count _ =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              exact guarded_rename weights rename environment (categoricalTable? count)
                (categoricalTable? count) fun _ => rfl
  | _ => intros; rfl

/-! ### Bounded retry -/

namespace Table

/-- The accepted part of `count` independent attempts, each drawn from
`outcomes`: a rejection gives way to the next attempt, an acceptance ends with
its payload, and `count` rejections in a row carry no mass at all. -/
def acceptedWithin {rejected accepted : Type} (outcomes : Table (Sum rejected accepted)) :
    Nat → Table accepted
  | 0 => 0
  | count + 1 =>
      outcomes.bind fun
        | .inl _ => acceptedWithin outcomes count
        | .inr value => Table.dirac value

/-- `count` independent attempts drawn from `outcomes`, answering the first
acceptance, or a left unit when all of them reject. -/
def retryWithin {accepted : Type} (outcomes : Table (Sum Unit accepted)) :
    Nat → Table (Sum Unit accepted)
  | 0 => Table.dirac (.inl ())
  | count + 1 =>
      outcomes.bind fun
        | .inl _ => retryWithin outcomes count
        | .inr value => Table.dirac (.inr value)

/-- The accepted part of a retry is `acceptedWithin`: integrating anything that
vanishes on the exhausted outcome against the retry integrates its payload
against the accepted part. -/
@[trust_claim] theorem integral_retryWithin {accepted : Type} (outcomes : Table (Sum Unit accepted))
    (integrand : accepted → NNTerm) (count : Nat) :
    ((retryWithin outcomes count).integral (Sum.elim (fun _ => NNTerm.zero) integrand)).denote =
      ((acceptedWithin outcomes count).integral integrand).denote := by
  induction count with
  | zero =>
      rw [retryWithin, acceptedWithin, integral_dirac, integral_zero]
      exact NNTerm.denote_zero
  | succ count induction =>
      rw [retryWithin, acceptedWithin, integral_bind, integral_bind]
      refine integral_congr _ fun row _ => ?_
      cases row.1 with
      | inl _ => exact induction
      | inr value => rw [integral_dirac, integral_dirac]; rfl

end Table

/-- Two binders the retry's continuation sits under, dropped. -/
theorem eval_tail_tail {context : Ctx} {first second : Ty}
    (value : first.denote base) (inner : second.denote base) (environment : Env base context) :
    Renaming.eval base (fun boundVar => Var.tail (Var.tail boundVar))
        (inner, (value, environment)) = environment := by
  apply Env.ext
  intro _ boundVar
  simp [Renaming.eval, Var.get]

/-- The retry's term table is `retryWithin` of its attempt's, at a payload type
the checker reads in full. -/
@[trust_claim] theorem table?_retry {context : Ctx} {ty : Ty} (attempt : context ⊢ Prob (Option ty))
    (total : ty.total = true) (finite : tabular ty = true) (environment : Env base context)
    {outcomes : Table ((ty% Option ty).denote base)}
    (found : table? attempt environment = some outcomes) :
    (count : Nat) →
      table? (Code.retry attempt count) environment = some (Table.retryWithin outcomes count)
  | 0 => by
      have pure : Pure (Val.inl (right := ty) (context := context) Val.unit) := by
        simp [Pure, Phrase.admitted, Ty.total, total]
      rw [Code.retry, table?_ret _ pure environment rfl]
      rfl
  | count + 1 => by
      rw [Code.retry, Table.retryWithin]
      refine table?_bind_of_source attempt _ environment found
        (bindTable?_of_rows _ _ _ fun row _ => ?_)
      have pure : Pure (Val.var (context := Ty.sum .unit ty :: context) .head) := by
        simp [Pure, Phrase.admitted, Ty.total, total]
      obtain ⟨outcome, _⟩ := row
      cases outcome with
      | inl rejected =>
          have accepted : accepts (Val.var (context := Ty.sum .unit ty :: context) .head) pure
              (Sum.inl rejected, environment) = true := rfl
          simp only [table?, dite_eq_left pure, accepted, if_true]
          show table? ((Code.retry attempt count).rename _) _ = _
          rw [table?_rename, eval_tail_tail]
          exact table?_retry attempt total finite environment found count
      | inr value =>
          have accepted : accepts (Val.var (context := Ty.sum .unit ty :: context) .head) pure
              (Sum.inr value, environment) = true :=
            accepts_of_full rfl (Cert.full_trusted ty finite value)
          simp only [table?, dite_eq_left pure, accepted, if_true]
          have payload : Pure (Val.inr (left := .unit)
              (Val.var (context := ty :: Ty.sum .unit ty :: context) .head)) := by
            simp [Pure, Phrase.admitted, Ty.total, total]
          have payloadAccepted : accepts (Val.inr (left := .unit)
              (Val.var (context := ty :: Ty.sum .unit ty :: context) .head)) payload
              (value, (Sum.inr value, environment)) = true :=
            accepts_of_full rfl (Cert.full_trusted ty finite value)
          show (if readable : Pure (Val.inr (left := .unit)
              (Val.var (context := ty :: Ty.sum .unit ty :: context) .head)) then
              if accepts _ readable (value, (Sum.inr value, environment)) = true then
                some (Table.dirac (Sum.inr value)) else none
            else none) = _
          rw [dite_eq_left payload, payloadAccepted]
          rfl

end RePPL.Ch.Finite
