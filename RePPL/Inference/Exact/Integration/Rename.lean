module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Inference.Exact.Integration.Code
public import RePPL.Ch.Surface.Derived.Bool
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Renaming commutes with the integrator translation

Translating a renamed phrase gives the phrase's translation, renamed along the
translated context map, and either translation exists exactly when the other
does. So a phrase that never reads a binder translates to code that never reads it.
-/

namespace RePPL.Inference.Exact.Integration.Rename

open RePPL.Ch

section Forms

variable {source target : Syntax.Core.Ctx} (rename : Syntax.Binding.Renaming source target)

@[trust_claim] theorem retCode_rename {ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase source (.val (Relation.integrator ty))) :
    Code.retCode (value.rename rename) = (Code.retCode value).rename rename := by
  simp only [Code.retCode, phrase_walk, Syntax.Core.Phrase.rename_comp] <;> rfl

@[trust_claim] theorem bindCode_rename {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade}
    (head : Syntax.Core.Phrase source (.val (Relation.integrator (.thunk left first))))
    (body : Syntax.Core.Phrase (Relation.integrator first :: source)
      (.val (Relation.integrator (.thunk right result)))) :
    Code.bindCode (head.rename rename) (body.rename (Syntax.Binding.Renaming.lift rename)) =
      (Code.bindCode head body).rename rename := by
  simp only [Code.bindCode, phrase_walk, Syntax.Core.Phrase.rename_comp,
      ← Syntax.Binding.Renaming.lift_comp] <;> rfl

@[trust_claim] theorem blockCode_rename {ty : Syntax.Type.Ty}
    (law : Syntax.Core.Phrase source (.code .prob ty))
    (read : Syntax.Core.Phrase (ty :: Code.continuationType ty :: source)
      (.val (Relation.integrator ty))) :
    Code.blockCode (law.rename rename)
        (read.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift rename))) =
      (Code.blockCode law read).rename rename := by
  simp only [Code.blockCode, phrase_walk, Syntax.Core.Phrase.rename_comp] <;> rfl

@[trust_claim] theorem scoreCode_rename
    (weight : Syntax.Core.Phrase source (.val (.real .nonneg))) :
    Code.scoreCode (weight.rename rename) = (Code.scoreCode weight).rename rename := by
  simp only [Code.scoreCode, phrase_walk, Syntax.Core.Phrase.rename_comp] <;> rfl

@[trust_claim] theorem sumCasesCode_rename {left right result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase source
      (.val (.sum (Relation.integrator left) (Relation.integrator right))))
    (leftBody : Syntax.Core.Phrase (Relation.integrator left :: source)
      (.val (Relation.integrator (.thunk grade result))))
    (rightBody : Syntax.Core.Phrase (Relation.integrator right :: source)
      (.val (Relation.integrator (.thunk grade result)))) :
    Code.sumCasesCode (scrutinee.rename rename)
        (leftBody.rename (Syntax.Binding.Renaming.lift rename))
        (rightBody.rename (Syntax.Binding.Renaming.lift rename)) =
      (Code.sumCasesCode scrutinee leftBody rightBody).rename rename := by
  simp only [Code.sumCasesCode, phrase_walk, Syntax.Core.Phrase.rename_comp,
      ← Syntax.Binding.Renaming.lift_comp] <;> rfl

end Forms

/-! ## The translation commutes with renaming -/

/-- One reading exists exactly when the other does, and is the other's carried along `carry`. -/
@[reducible, trust_claim] def Agree {α β : Type} (renamed : Meaning.Space.Values.Denotation α)
    (original : Meaning.Space.Values.Denotation β) (carry : β → α) : Prop :=
  (renamed.Dom ↔ original.Dom) ∧
    ∀ (defined : renamed.Dom) (exists_ : original.Dom),
      renamed.get defined = carry (original.get exists_)

namespace Agree

variable {α β γ δ ε ζ η θ : Type}

theorem total {value : α} {original : β} {carry : β → α} (same : value = carry original) :
    Agree (.total value) (.total original) carry :=
  ⟨Iff.rfl, fun _ _ => same⟩

theorem none {carry : β → α} : Agree (.none : Meaning.Space.Values.Denotation α) .none carry :=
  ⟨Iff.rfl, fun defined => defined.elim⟩

theorem map {renamed : Meaning.Space.Values.Denotation α}
    {original : Meaning.Space.Values.Denotation β} {carry : β → α} {carry' : δ → γ}
    (function : α → γ) (function' : β → δ) (child : Agree renamed original carry)
    (commutes : ∀ value, function (carry value) = carry' (function' value)) :
    Agree (renamed.map function) (original.map function') carry' :=
  ⟨child.1, fun defined exists_ => (congrArg function (child.2 defined exists_)).trans (commutes _)⟩

theorem map2 {left : Meaning.Space.Values.Denotation α} {left' : Meaning.Space.Values.Denotation β}
    {right : Meaning.Space.Values.Denotation γ} {right' : Meaning.Space.Values.Denotation δ}
    {leftCarry : β → α} {rightCarry : δ → γ} {carry : ζ → ε} (function : α → γ → ε)
    (function' : β → δ → ζ) (leftAgree : Agree left left' leftCarry)
    (rightAgree : Agree right right' rightCarry)
    (commutes : ∀ first second,
      function (leftCarry first) (rightCarry second) = carry (function' first second)) :
    Agree (left.map2 right function) (left'.map2 right' function') carry :=
  ⟨and_congr leftAgree.1 rightAgree.1,
    fun defined exists_ =>
      (congr (congrArg function (leftAgree.2 defined.1 exists_.1))
          (rightAgree.2 defined.2 exists_.2)).trans
        (commutes _ _)⟩

theorem map3 {first : Meaning.Space.Values.Denotation α}
    {first' : Meaning.Space.Values.Denotation β} {second : Meaning.Space.Values.Denotation γ}
    {second' : Meaning.Space.Values.Denotation δ} {third : Meaning.Space.Values.Denotation ε}
    {third' : Meaning.Space.Values.Denotation ζ} {firstCarry : β → α} {secondCarry : δ → γ}
    {thirdCarry : ζ → ε} {carry : θ → η} (function : α → γ → ε → η) (function' : β → δ → ζ → θ)
    (firstAgree : Agree first first' firstCarry) (secondAgree : Agree second second' secondCarry)
    (thirdAgree : Agree third third' thirdCarry)
    (commutes : ∀ a b c,
      function (firstCarry a) (secondCarry b) (thirdCarry c) = carry (function' a b c)) :
    Agree (first.map3 second third function) (first'.map3 second' third' function') carry :=
  ⟨and_congr firstAgree.1 (and_congr secondAgree.1 thirdAgree.1),
    fun defined exists_ =>
      (congr
          (congr (congrArg function (firstAgree.2 defined.1 exists_.1))
            (secondAgree.2 defined.2.1 exists_.2.1))
          (thirdAgree.2 defined.2.2 exists_.2.2)).trans
        (commutes _ _ _)⟩

end Agree

/-- A bind's body code agrees under renaming where the body's translation does. -/
theorem bodyCode_agree [Block.Blocks] {source target : Syntax.Core.Ctx}
    (rename : Syntax.Binding.Renaming source target) {bound : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (bound :: source) (.code grade result)) {renamed original}
    (child : Agree (renamed ()) (original ()) fun code =>
      code.rename (Block.integratorRenaming (Syntax.Binding.Renaming.lift rename))) :
    Agree (Code.bodyCode (body.rename (Syntax.Binding.Renaming.lift rename)) renamed)
      (Code.bodyCode body original) fun code =>
        code.rename (Block.integratorRenaming (Syntax.Binding.Renaming.lift rename)) := by
  have same := Block.Blocks.code?_rename rename body
  cases found : Block.Blocks.code? body with
  | none =>
      rw [found] at same
      rw [Code.bodyCode_of_miss found, Code.bodyCode_of_miss same]
      exact child
  | some code =>
      rw [found] at same
      rw [Code.bodyCode_of_block found, Code.bodyCode_of_block same]
      exact Agree.total rfl

/-- The renaming law: the translation of a renamed phrase is the renamed
translation, and either exists exactly when the other does. -/
@[trust_claim] theorem integratorCode_rename [Block.Blocks] {source : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment) :
    ∀ {target : Syntax.Core.Ctx} (rename : Syntax.Binding.Renaming source target),
      Agree (Code.integratorCode (phrase.rename rename)) (Code.integratorCode phrase)
        (fun code => code.rename (Block.integratorRenaming rename)) := by
  induction phrase with
  | var boundVar =>
      exact fun rename =>
        Agree.total
          (congrArg Syntax.Core.Phrase.var (Block.integratorRenaming_var boundVar rename).symm)
  | unit | argsNil => exact fun _ => Agree.total rfl
  | literal form _ =>
      intro _ _
      cases form <;> first | exact Agree.total rfl | exact Agree.none
  | reduce _ _ _ _
  | tabulate _ _
  | tensorIndex _ _ _ _
  | dotGeneral _ _ _ _ _ _ _
  | scatterAdd _ _ _ _ _ _ _
  | roll _ _
  | unroll _ _ _
  | fold _ _ _ _ _
  | superpose _ _ _
  | mem _ _ _
  | memRec _ _ _ _ _ _
  | vmap _ _ _ _
  | fix _ _ _ _
  | rankFix _ _ _ _ _ _ _
  | foldM _ _ _ _ _ _
  | normalizeTotal _ _ =>
      exact fun _ => Agree.none
  | atomEq _ _ left right =>
      exact fun rename =>
        Agree.map2 (fun l r => Syntax.Core.Phrase.atomEq l r)
          (fun l r => Syntax.Core.Phrase.atomEq l r) (left rename) (right rename) fun _ _ => rfl
  | indexEq _ _ left right =>
      exact fun rename =>
        Agree.map2 (fun l r => Syntax.Core.Phrase.indexEq l r)
          (fun l r => Syntax.Core.Phrase.indexEq l r) (left rename) (right rename) fun _ _ => rfl
  | indexArith op _ _ left right =>
      exact fun rename =>
        Agree.map2 (fun l r => Syntax.Core.Phrase.indexArith op l r)
          (fun l r => Syntax.Core.Phrase.indexArith op l r) (left rename) (right rename) fun _ _ =>
            rfl
  | pair _ _ left right =>
      exact fun rename =>
        Agree.map2 (fun l r => Syntax.Core.Phrase.pair l r) (fun l r => Syntax.Core.Phrase.pair l r)
          (left rename) (right rename) fun _ _ => rfl
  | app _ _ function argument =>
      exact fun rename =>
        Agree.map2 (fun f a => Syntax.Core.Phrase.app f a) (fun f a => Syntax.Core.Phrase.app f a)
          (function rename) (argument rename) fun _ _ => rfl
  | argsCons _ _ first rest =>
      exact fun rename =>
        Agree.map2 (fun f r => Syntax.Core.Phrase.argsCons f r)
          (fun f r => Syntax.Core.Phrase.argsCons f r) (first rename) (rest rename) fun _ _ => rfl
  | binary op _ _ left right =>
      exact fun rename =>
        Agree.map2 (Code.binaryCode op) (Code.binaryCode op) (left rename) (right rename)
          fun _ _ => by cases op <;> rfl
  | projectFirst _ child =>
      exact fun rename =>
        Agree.map (fun c => Syntax.Core.Phrase.projectFirst c)
          (fun c => Syntax.Core.Phrase.projectFirst c) (child rename) fun _ => rfl
  | projectSecond _ child =>
      exact fun rename =>
        Agree.map (fun c => Syntax.Core.Phrase.projectSecond c)
          (fun c => Syntax.Core.Phrase.projectSecond c) (child rename) fun _ => rfl
  | inl _ child =>
      exact fun rename =>
        Agree.map (fun c => Syntax.Core.Phrase.inl c) (fun c => Syntax.Core.Phrase.inl c)
          (child rename) fun _ => rfl
  | inr _ child =>
      exact fun rename =>
        Agree.map (fun c => Syntax.Core.Phrase.inr c) (fun c => Syntax.Core.Phrase.inr c)
          (child rename) fun _ => rfl
  | unary op _ child =>
      exact fun rename =>
        Agree.map (Code.unaryCode op) (Code.unaryCode op) (child rename)
          fun _ => by cases op <;> rfl
  | nullary op => exact fun _ => Agree.total (by cases op <;> rfl)
  | ite _ _ _ condition left right =>
      exact fun rename =>
        Agree.map3 (fun c l r => Syntax.Core.Phrase.ite c l r)
          (fun c l r => Syntax.Core.Phrase.ite c l r) (condition rename) (left rename)
          (right rename) fun _ _ _ => rfl
  | valueSumCases _ _ _ scrutinee left right =>
      exact fun rename =>
        Agree.map3 (fun s l r => Syntax.Core.Phrase.valueSumCases s l r)
          (fun s l r => Syntax.Core.Phrase.valueSumCases s l r) (scrutinee rename)
          (left (Syntax.Binding.Renaming.lift rename)) (right (Syntax.Binding.Renaming.lift rename))
          fun _ _ _ => by simp only [Block.integratorRenaming_lift]; rfl
  | lam _ body =>
      exact fun rename =>
        Agree.map (fun b => Syntax.Core.Phrase.lam b) (fun b => Syntax.Core.Phrase.lam b)
          (body (Syntax.Binding.Renaming.lift rename))
          fun _ => by simp only [Block.integratorRenaming_lift]; rfl
  | ret _ value =>
      exact fun rename =>
        Agree.map Code.retCode Code.retCode (value rename) fun value =>
          retCode_rename (Block.integratorRenaming rename) value
  | prim primitive _ arguments =>
      intro _ rename
      cases primitive with
      | uniform =>
          exact Agree.map (fun a => Code.blockCode (.prim .uniform a) (.var .head))
            (fun a => Code.blockCode (.prim .uniform a) (.var .head)) (arguments rename)
            fun value =>
              blockCode_rename (Block.integratorRenaming rename) (.prim .uniform value) (.var .head)
      | require requirement =>
          cases requirement with
          | positiveTotal shape =>
              exact Agree.map
                (fun a => Code.blockCode (.prim (.require (.positiveTotal shape)) a) (.var .head))
                (fun a => Code.blockCode (.prim (.require (.positiveTotal shape)) a) (.var .head))
                (arguments rename) fun value =>
                  blockCode_rename (Block.integratorRenaming rename)
                    (.prim (.require (.positiveTotal shape)) value) (.var .head)
  | fail => exact fun _ => Agree.total rfl
  | lift _ body => exact fun rename => body rename
  | promote _ body => exact fun rename => body rename
  | thunk _ body => exact fun rename => body rename
  | force _ child => exact fun rename => child rename
  | bind _ _ source body =>
      exact fun rename =>
        Agree.map2 Code.bindCode Code.bindCode (source rename)
          (bodyCode_agree rename _ (body (Syntax.Binding.Renaming.lift rename)))
          fun first second => by
            simp only [Block.integratorRenaming_lift]
            exact bindCode_rename (Block.integratorRenaming rename) first second
  | score _ weight =>
      exact fun rename =>
        Agree.map Code.scoreCode Code.scoreCode (weight rename) fun value =>
          scoreCode_rename (Block.integratorRenaming rename) value
  | sumCases _ _ _ scrutinee left right =>
      exact fun rename =>
        Agree.map3 Code.sumCasesCode Code.sumCasesCode (scrutinee rename)
          (left (Syntax.Binding.Renaming.lift rename)) (right (Syntax.Binding.Renaming.lift rename))
          fun s l r => by
            simp only [Block.integratorRenaming_lift]
            exact sumCasesCode_rename (Block.integratorRenaming rename) s l r

/-- A renamed phrase is accepted exactly when the phrase is. -/
@[trust_claim] theorem integrable_rename [Block.Blocks] {source target : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment)
    (rename : Syntax.Binding.Renaming source target) :
    Code.Integrable (phrase.rename rename) ↔ Code.Integrable phrase :=
  (integratorCode_rename phrase rename).1

/-- The code of a renamed phrase is the phrase's code, renamed. -/
@[trust_claim] theorem integrate_rename [Block.Blocks] {source target : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment)
    (rename : Syntax.Binding.Renaming source target)
    (integrable : Code.Integrable (phrase.rename rename)) :
    Code.integrate (phrase.rename rename) integrable =
      (Code.integrate phrase ((integrable_rename phrase rename).mp integrable)).rename
        (Block.integratorRenaming rename) :=
  (integratorCode_rename phrase rename).2 integrable _

end RePPL.Inference.Exact.Integration.Rename
