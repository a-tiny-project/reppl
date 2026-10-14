import RePPL.Ch.HigherOrder.Integration.Code
import RePPL.Ch.Substitution
import Trust.Claim

set_option autoImplicit false

/-!
# Renaming commutes with the integrator translation

Translating a renamed phrase gives the phrase's translation, renamed along the
translated context map, and either translation exists exactly when the other
does. So a phrase that never reads a binder translates to code that never reads it.
-/

namespace RePPL.Ch.HigherOrder.Integration

/-- A context map carried to translated contexts. -/
@[trust_claim] def integratorRenaming : {source target : Ctx} → Renaming source target →
    {ty : Ty} → Var (integratorContext source) ty → Var (integratorContext target) ty
  | [], _, _, _, boundVar => nomatch boundVar
  | _ :: _, _, rename, _, .head => integratorVar (rename .head)
  | _ :: _, _, rename, _, .tail boundVar =>
      integratorRenaming (fun boundVar => rename (.tail boundVar)) boundVar

@[trust_claim] theorem integratorRenaming_var {source target : Ctx} {ty : Ty}
    (boundVar : Var source ty) :
    ∀ rename : Renaming source target,
      integratorRenaming rename (integratorVar boundVar) = integratorVar (rename boundVar) := by
  induction boundVar with
  | head => intro rename; rfl
  | tail boundVar induction => intro rename; exact induction _

@[trust_claim] theorem integratorRenaming_skip {bound : Ty} : {source target : Ctx} →
    (rename : Renaming source target) → {ty : Ty} →
    (boundVar : Var (integratorContext source) ty) →
    integratorRenaming (fun boundVar => Var.tail (other := bound) (rename boundVar)) boundVar =
      .tail (integratorRenaming rename boundVar)
  | [], _, _, _, boundVar => nomatch boundVar
  | _ :: _, _, _, _, .head => rfl
  | _ :: _, _, rename, _, .tail boundVar =>
      integratorRenaming_skip (fun boundVar => rename (.tail boundVar)) boundVar

@[trust_claim] theorem integratorRenaming_lift {source target : Ctx} {bound : Ty}
    (rename : Renaming source target) :
    @integratorRenaming (bound :: source) (bound :: target) (Renaming.lift rename) =
      @Renaming.lift (integratorContext source) (integratorContext target) (integrator bound)
        (integratorRenaming rename) := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact integratorRenaming_skip rename boundVar

section Forms

variable {source target : Ctx} (rename : Renaming source target)

@[trust_claim] theorem retCode_rename {ty : Ty} (value : Phrase source (.val (integrator ty))) :
    retCode (value.rename rename) = (retCode value).rename rename := by
  simp only [retCode, Phrase.rename, Phrase.rename_comp] <;> rfl

@[trust_claim] theorem bindCode_rename {first result : Ty} {left right : Grade}
    (head : Phrase source (.val (integrator (.thunk left first))))
    (body : Phrase (integrator first :: source) (.val (integrator (.thunk right result)))) :
    bindCode (head.rename rename) (body.rename (Renaming.lift rename)) =
      (bindCode head body).rename rename := by
  simp only [bindCode, Phrase.rename, Phrase.rename_comp, ← Renaming.lift_comp] <;> rfl

@[trust_claim] theorem blockCode_rename {ty : Ty} (law : Phrase source (.code .prob ty))
    (read : Phrase (ty :: continuationType ty :: source) (.val (integrator ty))) :
    blockCode (law.rename rename) (read.rename (Renaming.lift (Renaming.lift rename))) =
      (blockCode law read).rename rename := by
  simp only [blockCode, Phrase.rename, Phrase.rename_comp] <;> rfl

@[trust_claim] theorem scoreCode_rename (weight : Phrase source (.val .nnreal)) :
    scoreCode (weight.rename rename) = (scoreCode weight).rename rename := by
  simp only [scoreCode, Phrase.rename, Phrase.rename_comp] <;> rfl

@[trust_claim] theorem sumCasesCode_rename {left right result : Ty} {grade : Grade}
    (scrutinee : Phrase source (.val (.sum (integrator left) (integrator right))))
    (leftBody : Phrase (integrator left :: source) (.val (integrator (.thunk grade result))))
    (rightBody : Phrase (integrator right :: source) (.val (integrator (.thunk grade result)))) :
    sumCasesCode (scrutinee.rename rename) (leftBody.rename (Renaming.lift rename))
        (rightBody.rename (Renaming.lift rename)) =
      (sumCasesCode scrutinee leftBody rightBody).rename rename := by
  simp only [sumCasesCode, Phrase.rename, Phrase.rename_comp, ← Renaming.lift_comp] <;> rfl

end Forms

/-! ## The translation commutes with renaming -/

/-- One reading exists exactly when the other does, and is the other's carried along `carry`. -/
@[reducible, trust_claim] def Agree {α β : Type} (renamed : Denotation α) (original : Denotation β)
    (carry : β → α) : Prop :=
  (renamed.Dom ↔ original.Dom) ∧
    ∀ (defined : renamed.Dom) (exists_ : original.Dom), renamed.get defined = carry (original.get exists_)

namespace Agree

variable {α β γ δ ε ζ η θ : Type}

theorem total {value : α} {original : β} {carry : β → α} (same : value = carry original) :
    Agree (.total value) (.total original) carry :=
  ⟨Iff.rfl, fun _ _ => same⟩

theorem none {carry : β → α} : Agree (.none : Denotation α) .none carry :=
  ⟨Iff.rfl, fun defined => defined.elim⟩

theorem map {renamed : Denotation α} {original : Denotation β} {carry : β → α} {carry' : δ → γ}
    (function : α → γ) (function' : β → δ) (child : Agree renamed original carry)
    (commutes : ∀ value, function (carry value) = carry' (function' value)) :
    Agree (renamed.map function) (original.map function') carry' :=
  ⟨child.1, fun defined exists_ => (congrArg function (child.2 defined exists_)).trans (commutes _)⟩

theorem map2 {left : Denotation α} {left' : Denotation β} {right : Denotation γ}
    {right' : Denotation δ} {leftCarry : β → α} {rightCarry : δ → γ} {carry : ζ → ε}
    (function : α → γ → ε) (function' : β → δ → ζ)
    (leftAgree : Agree left left' leftCarry) (rightAgree : Agree right right' rightCarry)
    (commutes : ∀ first second,
      function (leftCarry first) (rightCarry second) = carry (function' first second)) :
    Agree (left.map2 right function) (left'.map2 right' function') carry :=
  ⟨and_congr leftAgree.1 rightAgree.1, fun defined exists_ =>
    (congr (congrArg function (leftAgree.2 defined.1 exists_.1))
      (rightAgree.2 defined.2 exists_.2)).trans (commutes _ _)⟩

theorem map3 {first : Denotation α} {first' : Denotation β} {second : Denotation γ}
    {second' : Denotation δ} {third : Denotation ε} {third' : Denotation ζ}
    {firstCarry : β → α} {secondCarry : δ → γ} {thirdCarry : ζ → ε} {carry : θ → η}
    (function : α → γ → ε → η) (function' : β → δ → ζ → θ)
    (firstAgree : Agree first first' firstCarry) (secondAgree : Agree second second' secondCarry)
    (thirdAgree : Agree third third' thirdCarry)
    (commutes : ∀ a b c,
      function (firstCarry a) (secondCarry b) (thirdCarry c) = carry (function' a b c)) :
    Agree (first.map3 second third function) (first'.map3 second' third' function') carry :=
  ⟨and_congr firstAgree.1 (and_congr secondAgree.1 thirdAgree.1), fun defined exists_ =>
    (congr (congr (congrArg function (firstAgree.2 defined.1 exists_.1))
      (secondAgree.2 defined.2.1 exists_.2.1)) (thirdAgree.2 defined.2.2 exists_.2.2)).trans
      (commutes _ _ _)⟩

end Agree

/-- The categorical block is the same code under every lifted renaming. -/
theorem tailCode_rename {source target : Ctx} (rename : Renaming source target) {bound : Ty}
    {grade : Grade} {result : Ty} {body : Phrase (bound :: source) (.code grade result)}
    (tail : Distributions.Categorical.Tail body)
    (tail' : Distributions.Categorical.Tail (body.rename (Renaming.lift rename))) :
    tailCode tail' = (tailCode tail).rename (integratorRenaming (Renaming.lift rename)) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, _⟩ := tail
  obtain ⟨count', nonzero', sameBound, sameGrade, sameResult, _⟩ := tail'
  cases sameResult
  cases sameBound
  cases sameGrade
  simp only [integratorRenaming_lift]
  exact (congrArg (fun law => blockCode law (.var .head))
    (Distributions.Categorical.beneath_rename (integratorRenaming rename)).symm).trans
    (blockCode_rename (Renaming.lift (integratorRenaming rename))
      (@Distributions.Categorical.beneath count nonzero _) (.var .head))

/-- A bind's body code agrees under renaming where the body's translation does. -/
theorem bodyCode_agree {source target : Ctx} (rename : Renaming source target) {bound : Ty}
    {grade : Grade} {result : Ty} (body : Phrase (bound :: source) (.code grade result))
    {renamed original} (child : Agree (renamed ()) (original ()) fun code =>
      code.rename (integratorRenaming (Renaming.lift rename))) :
    Agree (bodyCode (body.rename (Renaming.lift rename)) renamed) (bodyCode body original)
      fun code => code.rename (integratorRenaming (Renaming.lift rename)) := by
  have same := Distributions.Categorical.tail?_rename rename body
  cases found : Distributions.Categorical.tail? body with
  | none =>
      rw [found] at same
      rw [bodyCode_of_miss found, bodyCode_of_miss (Option.not_isSome_iff_eq_none.mp fun hit =>
        Bool.false_ne_true (same.symm.trans hit))]
      exact child
  | some tail =>
      rw [found] at same
      obtain ⟨tail', found'⟩ := Option.isSome_iff_exists.mp same
      rw [bodyCode_of_tail found, bodyCode_of_tail found']
      exact Agree.total (tailCode_rename rename tail tail')

/-- The renaming law: the translation of a renamed phrase is the renamed
translation, and either exists exactly when the other does. -/
@[trust_claim] theorem integratorCode_rename {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (rename : Renaming source target),
      Agree (integratorCode (phrase.rename rename)) (integratorCode phrase)
        (fun code => code.rename (integratorRenaming rename)) := by
  induction phrase with
  | var boundVar =>
      exact fun rename => Agree.total (congrArg Phrase.var (integratorRenaming_var boundVar rename).symm)
  | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | argsNil =>
      exact fun _ => Agree.total rfl
  | literal form _ =>
      intro _ _
      cases form
      · exact Agree.total rfl
      · exact Agree.none
  | reduce _ _ _ _ | tabulate _ _ | tensorIndex _ _ _ _ | listNil | listCons _ _ _ _ | listView _ _
    | listFold _ _ _ _ _ _ | normalize _ _ | superpose _ _ _ | mem _ _ _ | vmap _ _ _ _
    | recur _ _ =>
      exact fun _ => Agree.none
  | atomEq _ _ left right =>
      exact fun rename => Agree.map2 (fun l r => Phrase.atomEq l r) (fun l r => Phrase.atomEq l r)
        (left rename) (right rename) fun _ _ => rfl
  | indexEq _ _ left right =>
      exact fun rename => Agree.map2 (fun l r => Phrase.indexEq l r) (fun l r => Phrase.indexEq l r)
        (left rename) (right rename) fun _ _ => rfl
  | indexArith op _ _ left right =>
      exact fun rename => Agree.map2 (fun l r => Phrase.indexArith op l r)
        (fun l r => Phrase.indexArith op l r) (left rename) (right rename) fun _ _ => rfl
  | pair _ _ left right =>
      exact fun rename => Agree.map2 (fun l r => Phrase.pair l r) (fun l r => Phrase.pair l r)
        (left rename) (right rename) fun _ _ => rfl
  | app _ _ function argument =>
      exact fun rename => Agree.map2 (fun f a => Phrase.app f a) (fun f a => Phrase.app f a)
        (function rename) (argument rename) fun _ _ => rfl
  | argsCons _ _ first rest =>
      exact fun rename => Agree.map2 (fun f r => Phrase.argsCons f r) (fun f r => Phrase.argsCons f r)
        (first rename) (rest rename) fun _ _ => rfl
  | binary op _ _ left right =>
      exact fun rename => Agree.map2 (binaryCode op) (binaryCode op) (left rename) (right rename)
        fun _ _ => by cases op <;> rfl
  | projectFirst _ child =>
      exact fun rename => Agree.map (fun c => Phrase.projectFirst c) (fun c => Phrase.projectFirst c) (child rename) fun _ => rfl
  | projectSecond _ child =>
      exact fun rename => Agree.map (fun c => Phrase.projectSecond c) (fun c => Phrase.projectSecond c) (child rename) fun _ => rfl
  | inl _ child =>
      exact fun rename => Agree.map (fun c => Phrase.inl c) (fun c => Phrase.inl c) (child rename) fun _ => rfl
  | inr _ child =>
      exact fun rename => Agree.map (fun c => Phrase.inr c) (fun c => Phrase.inr c) (child rename) fun _ => rfl
  | unary op _ child =>
      exact fun rename => Agree.map (unaryCode op) (unaryCode op) (child rename)
        fun _ => by cases op <;> rfl
  | nullary op =>
      exact fun _ => Agree.total (by cases op; rfl)
  | ite _ _ _ condition left right =>
      exact fun rename => Agree.map3 (fun c l r => Phrase.ite c l r) (fun c l r => Phrase.ite c l r)
        (condition rename) (left rename) (right rename) fun _ _ _ => rfl
  | valueSumCases _ _ _ scrutinee left right =>
      exact fun rename => Agree.map3 (fun s l r => Phrase.valueSumCases s l r)
        (fun s l r => Phrase.valueSumCases s l r) (scrutinee rename) (left (Renaming.lift rename))
        (right (Renaming.lift rename)) fun _ _ _ => by simp only [integratorRenaming_lift]; rfl
  | lam _ body =>
      exact fun rename => Agree.map (fun b => Phrase.lam b) (fun b => Phrase.lam b) (body (Renaming.lift rename))
        fun _ => by simp only [integratorRenaming_lift]; rfl
  | ret _ value =>
      exact fun rename => Agree.map retCode retCode (value rename)
        fun value => retCode_rename (integratorRenaming rename) value
  | realFn function _ argument =>
      exact fun rename => Agree.map (fun a => blockCode (.realFn function a) (.var .head))
        (fun a => blockCode (.realFn function a) (.var .head)) (argument rename)
        fun value => blockCode_rename (integratorRenaming rename) (.realFn function value) (.var .head)
  | prim primitive _ arguments =>
      intro _ rename
      cases primitive with
      | uniform =>
          exact Agree.map (fun a => blockCode (.prim .uniform a) (.var .head))
            (fun a => blockCode (.prim .uniform a) (.var .head)) (arguments rename)
            fun value => blockCode_rename (integratorRenaming rename) (.prim .uniform value) (.var .head)
      | categorical count nonzero positive =>
          exact Agree.map (fun a => blockCode (.prim (.categorical count nonzero positive) a) (.var .head))
            (fun a => blockCode (.prim (.categorical count nonzero positive) a) (.var .head)) (arguments rename)
            fun value => blockCode_rename (integratorRenaming rename) (.prim (.categorical count nonzero positive) value) (.var .head)
  | lift _ body => exact fun rename => body rename
  | thunk _ body => exact fun rename => body rename
  | force _ child => exact fun rename => child rename
  | bind _ _ source body =>
      exact fun rename => Agree.map2 bindCode bindCode (source rename)
        (bodyCode_agree rename _ (body (Renaming.lift rename)))
        fun first second => by
          simp only [integratorRenaming_lift]
          exact bindCode_rename (integratorRenaming rename) first second
  | score _ weight =>
      exact fun rename => Agree.map scoreCode scoreCode (weight rename)
        fun value => scoreCode_rename (integratorRenaming rename) value
  | sumCases _ _ _ scrutinee left right =>
      exact fun rename => Agree.map3 sumCasesCode sumCasesCode (scrutinee rename)
        (left (Renaming.lift rename)) (right (Renaming.lift rename)) fun s l r => by
          simp only [integratorRenaming_lift]
          exact sumCasesCode_rename (integratorRenaming rename) s l r

/-- A renamed phrase is accepted exactly when the phrase is. -/
@[trust_claim] theorem integrable_rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (rename : Renaming source target) :
    Integrable (phrase.rename rename) ↔ Integrable phrase :=
  (integratorCode_rename phrase rename).1

/-- The code of a renamed phrase is the phrase's code, renamed. -/
@[trust_claim] theorem integrate_rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (rename : Renaming source target)
    (integrable : Integrable (phrase.rename rename)) :
    integrate (phrase.rename rename) integrable =
      (integrate phrase ((integrable_rename phrase rename).mp integrable)).rename
        (integratorRenaming rename) :=
  (integratorCode_rename phrase rename).2 integrable _

end RePPL.Ch.HigherOrder.Integration
