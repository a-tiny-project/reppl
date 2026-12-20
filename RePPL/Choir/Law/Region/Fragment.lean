module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Lower.Region
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Normalize
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Values

private theorem _root_.RePPL.Choir.Dialect.Region.false_of_not_true {value : Bool}
    (holds : (!value) = true) : value = false := by
  cases value <;> simp_all

/-- Renaming changes variable positions, not the syntax that may construct an
unsafe suspension. Free variables of higher type remain allowed. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.suspends_rename {context target : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) (rename : Renaming context target) :
    Dialect.Region.suspends (phrase.rename rename) = Dialect.Region.suspends phrase := by
  induction phrase generalizing target <;> simp_all only [phrase_walk, Dialect.Region.suspends]

/-- The substitution's values construct no suspension. This permits free
variables and applications at higher type. -/
def _root_.RePPL.Choir.Dialect.Region.ImagesSupported {source target : Ctx}
    (substitution : Substitution source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), Dialect.Region.suspends (substitution boundVar) = false

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.ImagesSupported.lift {source target : Ctx}
    {bound : Ty} {substitution : Substitution source target}
    (images : Dialect.Region.ImagesSupported substitution) :
    Dialect.Region.ImagesSupported (Substitution.lift (bound := bound) substitution) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      show Dialect.Region.suspends ((substitution boundVar).rename (Renaming.weaken bound)) = false
      rw [Dialect.Region.suspends_rename]
      exact images boundVar

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.ImagesSupported.id {context : Ctx} :
    Dialect.Region.ImagesSupported (Substitution.id (context := context)) :=
  fun _ => rfl

/-- Substitution preserves the value/density boundary, including beneath
binders. This is syntax closure, independent of any global-reading premise. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.suspends_subst {source : Ctx}
    {judgment : Judgment} (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (substitution : Substitution source target),
      Dialect.Region.ImagesSupported substitution →
        Dialect.Region.suspends phrase = false →
        Dialect.Region.suspends (phrase.subst substitution) = false := by
  induction phrase <;>
    intro target substitution images allowed <;>
    revert allowed <;>
    simp only [Dialect.Region.suspends, phrase_walk, Bool.or_eq_false_iff, Bool.true_eq_false,
      false_implies, and_imp, implies_true] <;>
    intros <;>
    (try repeat' apply And.intro) <;>
    solve_by_elim only [*, Dialect.Region.ImagesSupported.lift]

/-- A supported value can be substituted for the head variable without
introducing a suspended computation into the density. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.suspends_instantiate {context : Ctx}
    {bound : Ty} {judgment : Judgment} (phrase : Phrase (bound :: context) judgment)
    (value : Val context bound) (allowed : Dialect.Region.suspends phrase = false)
    (valueAllowed : Dialect.Region.suspends value = false) :
    Dialect.Region.suspends (phrase.instantiate value) = false := by
  apply Dialect.Region.suspends_subst phrase (Substitution.single value) _ allowed
  intro ty boundVar
  cases boundVar with
  | head => exact valueAllowed
  | tail _ => rfl

/-- A suspension-free value is safe on every region. This is a consequence of
the supported syntax through the safety rules, with no first-order restriction and no assumption of a
global reading. In particular, free functions and pure applications stay in
the fragment. Constructing a thunk with an uncertifiable body does not. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.value_safe {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment) [notCode : NotCode judgment]
    (allowed : Dialect.Region.suspends phrase = false) :
    ∀ scope : Safe.Region context, Safe phrase scope := by
  revert notCode allowed
  induction phrase with
  | var | unit | literal | nullary | argsNil => intros; safe
  | ret
  | prim
  | lift
  | bind
  | score
  | sumCases
  | superpose
  | mem
  | memRec
  | vmap
  | force
  | promote
  | fail
  | fix
  | rankFix
  | foldM
  | normalizeTotal =>
      intro notCode
      exact (notCode.notCode _ _ rfl).elim
  | thunk => intro _ allowed; cases allowed
  | unary _ _ childIH
  | projectFirst _ childIH
  | projectSecond _ childIH
  | inl _ childIH
  | inr _ childIH
  | reduce _ _ _ childIH
  | roll _ childIH
  | unroll _ _ childIH =>
      intro _ allowed scope
      have childSafe := childIH allowed Probability.Measure.Set.univ
      safe
  | binary _ _ _ leftIH rightIH
  | atomEq _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH
  | indexArith _ _ _ leftIH rightIH
  | pair _ _ leftIH rightIH
  | app _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH
  | dotGeneral _ _ _ _ _ leftIH rightIH
  | argsCons _ _ leftIH rightIH
  | fold _ _ _ leftIH rightIH =>
      intro _ allowed scope
      simp only [Dialect.Region.suspends, Bool.or_eq_false_iff] at allowed
      have leftSafe := leftIH allowed.1 Probability.Measure.Set.univ
      have rightSafe := rightIH allowed.2 Probability.Measure.Set.univ
      safe
  | lam _ childIH | tabulate _ childIH =>
      intro _ allowed scope
      have childSafe := childIH allowed Probability.Measure.Set.univ
      safe
  | valueSumCases _ _ _ firstIH secondIH thirdIH | ite _ _ _ firstIH secondIH thirdIH
  | scatterAdd _ _ _ _ firstIH secondIH thirdIH =>
      intro _ allowed scope
      simp only [Dialect.Region.suspends, Bool.or_eq_false_iff] at allowed
      have firstSafe := firstIH allowed.1 Probability.Measure.Set.univ
      have secondSafe := secondIH allowed.2.1 Probability.Measure.Set.univ
      have thirdSafe := thirdIH allowed.2.2 Probability.Measure.Set.univ
      safe

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.supported_bind_plain {context : Ctx}
    {first result : Ty} {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right result) (plain : source.isNormalizeTotal = false) :
    Dialect.Region.supported (Phrase.bind source body) =
      (Dialect.Region.supported source && Dialect.Region.supported body) := by
  cases source <;> first | rfl | cases plain

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.buildUnchecked_bind_plain {context : Ctx}
    {first result : Ty} {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right result)
    (density : Val (result :: context) (.real .nonneg)) (plain : source.isNormalizeTotal = false) :
    Dialect.Region.buildUnchecked (Phrase.bind source body) density =
      Dialect.Region.recognized (Phrase.bind source body) density (fun _ =>
        (Dialect.Region.buildUnchecked body
            (density.rename (Renaming.lift (Renaming.weaken first)))).bind
          fun continued =>
            (Dialect.Region.buildUnchecked source continued.1).bind fun started =>
              some (started.1, Phrase.bind started.2 continued.2)) := by
  cases source <;> first | rfl | cases plain

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.supported_plain {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment)
    (allowed : Dialect.Region.supported phrase = true) : phrase.isNormalizeTotal = false := by
  cases phrase <;> first | rfl | cases allowed

@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.recognized_cases {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    {density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)}
    {otherwise : Unit → Option (Dialect.Region.Built context (Dialect.Region.produces judgment))}
    {built : Dialect.Region.Built context (Dialect.Region.produces judgment)}
    (found : Dialect.Region.recognized phrase density otherwise = some built) :
    (∃ call : RePPL.Distributions.Categorical.Code.Call phrase,
        built = Dialect.Region.called call density) ∨
      (∃ call : Dialect.Region.LiftedCall phrase,
        built = Dialect.Region.calledLifted call density) ∨
      otherwise () = some built := by
  unfold Dialect.Region.recognized at found
  revert found
  cases (Dialect.Region.readCall phrase).2 with
  | none => intro found; exact Or.inr (Or.inr found)
  | some call =>
      cases call with
      | inl direct => intro found; exact Or.inl ⟨direct, (Option.some.inj found).symm⟩
      | inr lifted => intro found; exact Or.inr (Or.inl ⟨lifted, (Option.some.inj found).symm⟩)

/-- The checked code syntax derives safety on every region, including the
extra lanes a categorical zero-mass fallback may visit. It adds no reading
premise to the public regional answer. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.code_safe :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      Dialect.Region.supported phrase = true →
      ∀ scope : Safe.Region context, Safe phrase scope
  | _, _, .ret value, allowed, scope =>
      Safe.ret (Dialect.Region.value_safe value (Dialect.Region.false_of_not_true allowed) scope)
  | _, _, .score weight, allowed, scope =>
      Safe.score (Dialect.Region.value_safe weight (Dialect.Region.false_of_not_true allowed) scope)
  | _, _, .prim _ arguments, allowed, scope =>
      Safe.prim _
        (Dialect.Region.value_safe arguments (Dialect.Region.false_of_not_true allowed) scope)
  | _, _, .lift body, allowed, scope => Safe.lift (code_safe body allowed scope)
  | _, _, .bind (left := left) (first := first) source body, allowed, scope =>
      match left, first, source, body, Code.totalView source with
      | _, _, .normalizeTotal region, continuation, .total _ => by
          change (match Code.okTail? continuation with
            | none => false
            | some _ => Dialect.Region.supported region) = true at allowed
          cases found : Code.okTail? continuation with
          | none => rw [found] at allowed; cases allowed
          | some projection =>
              have regionSafe := code_safe region (by simpa only [found] using allowed) scope
              obtain ⟨rfl, rfl, code⟩ := projection.down
              cases eq_of_heq code
              exact Safe.normalizeOk regionSafe
      | _, _, source, body, .plain plain => by
          rw [Dialect.Region.supported_bind_plain source body plain] at allowed
          have both : _ ∧ _ := (Bool.and_eq_true _ _).mp allowed
          exact Safe.Meaning.bind_safe source body (code_safe source both.1 scope)
            (code_safe body both.2 _)
  | _, _, .sumCases scrutinee left right, allowed, scope => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      have branches := (Bool.and_eq_true _ _).mp parts.2
      exact Safe.sumCases
        (Dialect.Region.value_safe scrutinee (Dialect.Region.false_of_not_true parts.1) scope)
        (code_safe left branches.1 _) (code_safe right branches.2 _)
  | _, _, .superpose _ body, allowed, scope => Safe.superpose _ (code_safe body allowed _)
  | _, _, .vmap values body, allowed, scope => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      exact Safe.vmap
        (Dialect.Region.value_safe values (Dialect.Region.false_of_not_true parts.1) scope)
        (code_safe body parts.2 _)
  | _, _, .var _, allowed, _ | _, _, .unit, allowed, _
  | _, _, .atomEq _ _, allowed, _
  | _, _, .indexEq _ _, allowed, _ | _, _, .indexArith _ _ _, allowed, _
  | _, _, .literal _ _, allowed, _
  | _, _, .pair _ _, allowed, _ | _, _, .projectFirst _, allowed, _
  | _, _, .projectSecond _, allowed, _ | _, _, .inl _, allowed, _ | _, _, .inr _, allowed, _
  | _, _, .valueSumCases _ _ _, allowed, _ | _, _, .lam _, allowed, _ | _, _, .app _ _, allowed, _
  | _, _, .ite _ _ _, allowed, _ | _, _, .nullary _, allowed, _ | _, _, .unary _ _, allowed, _
  | _, _, .binary _ _ _, allowed, _ | _, _, .reduce _ _ _, allowed, _
  | _, _, .tabulate _, allowed, _ | _, _, .tensorIndex _ _, allowed, _
  | _, _, .dotGeneral _ _ _ _ _, allowed, _ | _, _, .scatterAdd _ _ _ _, allowed, _
  | _, _, .thunk _, allowed, _
  | _, _, .argsNil, allowed, _ | _, _, .argsCons _ _, allowed, _
  | _, _, .mem _ _, allowed, _
  | _, _, .memRec _ _ _ _, allowed, _
  | _, _, .rankFix _ _ _ _, allowed, _
  | _, _, .force _, allowed, _
  | _, _, .promote _, allowed, _
  | _, _, .fail, allowed, _
  | _, _, .fix _ _, allowed, _
  | _, _, .foldM _ _ _, allowed, _
  | _, _, .normalizeTotal _, allowed, _ => (Bool.false_ne_true allowed).elim
termination_by structural _ _ phrase => phrase

/-- Successful public construction carries both admission checks. These are
syntax facts, not global-reading premises supplied by a caller. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.build_supported {context : Ctx}
    {judgment : Judgment} {phrase : Phrase context judgment}
    {density : Val (Dialect.Region.produces judgment :: context) (.real .nonneg)}
    {built : Dialect.Region.Built context (Dialect.Region.produces judgment)}
    (found : Dialect.Region.build phrase density = some built) :
    Dialect.Region.supported phrase = true ∧ Dialect.Region.suspends density = false := by
  unfold Dialect.Region.build at found
  split at found
  · rename_i admitted
    exact (Bool.and_eq_true _ _).mp admitted |>.imp_right Dialect.Region.false_of_not_true
  · cases found

/-- The dedicated nested projection stays in the supported fragment, even
though the raw suspension predicate rejects its force and failure syntax. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.supported_normalizeOk {context : Ctx}
    {result : Ty} (body : Code context .sfin result) :
    Dialect.Region.supported (Code.normalizeOk body) = Dialect.Region.supported body :=
  rfl

/-- Nested normalization tilts its body, then divides by the body's untilted
mass behind the positive classifier. At zero untilted mass it answers zero. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.buildUnchecked_normalizeOk {context : Ctx}
    {result : Ty} (body : Code context .sfin result)
    (density : Val (result :: context) (.real .nonneg)) :
    Dialect.Region.buildUnchecked (Code.normalizeOk body) density =
      (Dialect.Region.buildUnchecked body density).bind (fun tilted =>
        (Dialect.Region.buildUnchecked body Dialect.Region.one).map
          (Dialect.Region.normalized tilted)) := by
  change Option.map (fun built => built) _ = _
  rw [Option.map_id_fun']
  rfl

/-- Substituting values preserves the outer constructor of a code source. -/
private theorem _root_.RePPL.Choir.Dialect.Region.normalizeTag_subst {source target : Ctx}
    {grade : Grade} {result : Ty} (phrase : Code source grade result)
    (substitution : Substitution source target) :
    (phrase.subst substitution).isNormalizeTotal = phrase.isNormalizeTotal := by
  cases phrase <;> rfl

/-- The syntax owner's closed projection commutes with value substitution. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.normalizeOk_subst {source target : Ctx}
    {result : Ty} (body : Code source .sfin result) (substitution : Substitution source target) :
    (Code.normalizeOk body).subst substitution = Code.normalizeOk (body.subst substitution) :=
  rfl

/-- Supported code stays supported under suspension-free value substitution.
The recognized nested projection is preserved as the owner's exact form. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.supported_subst :
    {source : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase source judgment) →
      {target : Ctx} →
      (substitution : Substitution source target) →
      Dialect.Region.ImagesSupported substitution →
      Dialect.Region.supported phrase = true →
      Dialect.Region.supported (phrase.subst substitution) = true
  | _, _, .ret value, _, substitution, images, allowed => by
      change (!Dialect.Region.suspends (value.subst substitution)) = true
      rw [Dialect.Region.suspends_subst value substitution images
          (Dialect.Region.false_of_not_true allowed)]
      rfl
  | _, _, .score weight, _, substitution, images, allowed => by
      change (!Dialect.Region.suspends (weight.subst substitution)) = true
      rw [Dialect.Region.suspends_subst weight substitution images
          (Dialect.Region.false_of_not_true allowed)]
      rfl
  | _, _, .prim primitive arguments, _, substitution, images, allowed => by
      change (!Dialect.Region.suspends (arguments.subst substitution)) = true
      rw [Dialect.Region.suspends_subst arguments substitution images
          (Dialect.Region.false_of_not_true allowed)]
      rfl
  | _, _, .lift body, _, substitution, images, allowed =>
      supported_subst body substitution images allowed
  | _, _, .bind (left := left) (first := first) source body, _, substitution, images, allowed =>
      match left, first, source, body, Code.totalView source with
      | _, _, .normalizeTotal region, continuation, .total _ => by
          change (match Code.okTail? continuation with
            | none => false
            | some _ => Dialect.Region.supported region) = true at allowed
          cases projection : Code.okTail? continuation with
          | none => rw [projection] at allowed; cases allowed
          | some view =>
              have regionAllowed : Dialect.Region.supported region = true := by
                simpa only [projection] using allowed
              have continued := supported_subst region substitution images regionAllowed
              obtain ⟨rfl, rfl, code⟩ := view.down
              cases eq_of_heq code
              change Dialect.Region.supported ((Code.normalizeOk region).subst substitution) = true
              rw [Dialect.Region.normalizeOk_subst, Dialect.Region.supported_normalizeOk]
              exact continued
      | _, _, source, body, .plain plain => by
          rw [Dialect.Region.supported_bind_plain source body plain] at allowed
          have parts := (Bool.and_eq_true _ _).mp allowed
          change Dialect.Region.supported (Phrase.bind (source.subst substitution)
            (body.subst substitution.lift)) = true
          rw [Dialect.Region.supported_bind_plain _ _
              ((Dialect.Region.normalizeTag_subst source substitution).trans plain)]
          exact (Bool.and_eq_true _ _).mpr ⟨supported_subst source substitution images parts.1,
            supported_subst body substitution.lift images.lift parts.2⟩
  | _, _, .sumCases scrutinee first second, _, substitution, images, allowed => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      have branches := (Bool.and_eq_true _ _).mp parts.2
      change (!Dialect.Region.suspends (scrutinee.subst substitution) &&
        (Dialect.Region.supported (first.subst substitution.lift) && Dialect.Region.supported (second.subst substitution.lift))) = true
      rw [Dialect.Region.suspends_subst scrutinee substitution images
          (Dialect.Region.false_of_not_true parts.1),
        supported_subst first substitution.lift images.lift branches.1,
        supported_subst second substitution.lift images.lift branches.2]
      rfl
  | _, _, .superpose countable body, _, substitution, images, allowed =>
      supported_subst body substitution.lift images.lift allowed
  | _, _, .vmap values body, _, substitution, images, allowed => by
      have parts := (Bool.and_eq_true _ _).mp allowed
      change (!Dialect.Region.suspends (values.subst substitution) && Dialect.Region.supported (body.subst substitution.lift)) = true
      rw [Dialect.Region.suspends_subst values substitution images
          (Dialect.Region.false_of_not_true parts.1),
        supported_subst body substitution.lift images.lift parts.2]
      rfl
  | _, _, .var _, _, _, _, allowed | _, _, .unit, _, _, _, allowed
  | _, _, .atomEq _ _, _, _, _, allowed | _, _, .indexEq _ _, _, _, _, allowed
  | _, _, .indexArith _ _ _, _, _, _, allowed
  | _, _, .literal _ _, _, _, _, allowed | _, _, .pair _ _, _, _, _, allowed
  | _, _, .projectFirst _, _, _, _, allowed | _, _, .projectSecond _, _, _, _, allowed
  | _, _, .inl _, _, _, _, allowed | _, _, .inr _, _, _, _, allowed
  | _, _, .valueSumCases _ _ _, _, _, _, allowed | _, _, .lam _, _, _, _, allowed
  | _, _, .app _ _, _, _, _, allowed | _, _, .ite _ _ _, _, _, _, allowed
  | _, _, .nullary _, _, _, _, allowed | _, _, .unary _ _, _, _, _, allowed
  | _, _, .binary _ _ _, _, _, _, allowed | _, _, .reduce _ _ _, _, _, _, allowed
  | _, _, .tabulate _, _, _, _, allowed | _, _, .tensorIndex _ _, _, _, _, allowed
  | _, _, .dotGeneral _ _ _ _ _, _, _, _, allowed | _, _, .scatterAdd _ _ _ _, _, _, _, allowed
  | _, _, .thunk _, _, _, _, allowed
  | _, _, .argsNil, _, _, _, allowed
  | _, _, .argsCons _ _, _, _, _, allowed | _, _, .mem _ _, _, _, _, allowed
  | _, _, .memRec _ _ _ _, _, _, _, allowed | _, _, .force _, _, _, _, allowed
  | _, _, .promote _, _, _, _, allowed
  | _, _, .fail, _, _, _, allowed | _, _, .fix _ _, _, _, _, allowed
  | _, _, .rankFix _ _ _ _, _, _, _, allowed
  | _, _, .foldM _ _ _, _, _, _, allowed
  | _, _, .normalizeTotal _, _, _, _, allowed => (Bool.false_ne_true allowed).elim
termination_by structural _ _ phrase => phrase

/-- Renaming is a suspension-free substitution, so it preserves the checked
code fragment at arbitrary environment types. -/
@[trust_claim] theorem _root_.RePPL.Choir.Dialect.Region.supported_rename {source target : Ctx}
    {judgment : Judgment} (phrase : Phrase source judgment) (rename : Renaming source target)
    (allowed : Dialect.Region.supported phrase = true) :
    Dialect.Region.supported (phrase.rename rename) = true := by
  rw [← Phrase.subst_ofRenaming]
  exact Dialect.Region.supported_subst phrase (Substitution.ofRenaming rename) (fun _ => rfl)
    allowed

end RePPL.Choir.Region
