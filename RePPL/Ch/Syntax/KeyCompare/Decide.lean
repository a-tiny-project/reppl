module
public import RePPL.Ch.Syntax.KeyCompare
public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Syntax.Shape

import RePPL.Ch.Syntax.EvalSimp

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.KeyCompare

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

def Admits {A B : Ty} (s : Same A B) : Prop :=
  ∀ {Δ : Ctx} (x : Val Δ A) (y : Val Δ B), Pure x → Pure y → Pure (s x y)

theorem tot : (∀ l r : Ty, (Ty.product l r).total = (l.total && r.total)) ∧
    (∀ l r : Ty, (Ty.sum l r).total = (l.total && r.total)) ∧
    (∀ l r : Ty, (Ty.arrow l r).total = (l.total && r.total)) ∧
    (∀ (shape : Shape) (e : Ty), (Ty.tensor shape e).total = e.total) ∧
    (∀ e : Ty, (Ty.list e).total = e.total) ∧
    (∀ shape : Shape, (Ty.index shape).total = true) ∧
    (∀ g r, (Ty.thunk g r).total = false) ∧
    (∀ d : Domain, (Ty.real d).total = true) ∧
    Ty.unit.total = true ∧ Ty.bool.total = true ∧ Ty.atom.total = true ∧ Ty.nat.total = true :=
  total_reads

theorem bind2_pure {Γ : Ctx} {A B : Ty} (a : Val Γ A) (b : Val Γ B) (body : Val (B :: A :: Γ) .bool)
    (hA : A.total = true) (hB : B.total = true) (pa : Pure a) (pb : Pure b) (pbody : Pure body) :
    Pure (bind2 a b body) := by
  simp only [Core.Pure, bind2, Phrase.admitted, tot.2.2.1, hA, hB, tot.2.2.2.2.2.2.2.2.2.1, pa, pb,
    pbody, Bool.and_self]

theorem sumSame_admits {A A' B B' : Ty} {left : Same A A'} {right : Same B B'}
    (hA : A.total = true) (hA' : A'.total = true) (hB : B.total = true) (hB' : B'.total = true)
    (pl : Admits left) (pr : Admits right) : Admits (sumSame left right) := by
  intro Δ x y px py
  refine bind2_pure x y _ (by simp [tot.2.1, hA, hB]) (by simp [tot.2.1, hA', hB']) px py ?_
  have l := pl (Δ := A' :: A :: Ty.sum A' B' :: Ty.sum A B :: Δ) bound1 bound0 hA hA'
  have r := pr (Δ := B' :: B :: Ty.sum A' B' :: Ty.sum A B :: Δ) bound1 bound0 hB hB'
  simp only [Core.Pure, Phrase.admitted, tot.2.1, hA, hA', hB, hB', Bool.and_self] at l r ⊢
  try simp [l, r]


theorem data_total {children : Children} {fields : Fields children} {sort : Nat} :
    (Ty.data children fields sort).total = fields.total := rfl

theorem results_total {children : Children} {fields : Fields children} (total : fields.total = true) :
    (sortOf : Nat → Nat) → (m c : Nat) → ((results children fields sortOf m).getD c .unit).total = true
  | _, 0, _ => rfl
  | _, _ + 1, 0 => by simp only [results, List.getD_cons_zero, tot.2.2.1, data_total, total, tot.2.2.2.2.2.2.2.2.2.1, Bool.and_self]
  | sortOf, m + 1, c + 1 => results_total total (fun c => sortOf (c + 1)) m c

theorem children_total (child : Nat → Ty) (childTotal : ∀ c, (child c).total = true) :
    (head : Nat) → (rest : List Nat) → (Ty.children child head rest).total = true
  | head, [] => childTotal head
  | head, next :: rest => by
      simp only [Ty.children, tot.1, childTotal, children_total child childTotal next rest, Bool.and_self]

theorem part_total (child : Nat → Ty) (childTotal : ∀ c, (child c).total = true) {field : Ty}
    (fieldTotal : field.total = true) :
    (kids : List Nat) → (Ty.part child kids field).total = true
  | [] => fieldTotal
  | head :: rest => by
      simp only [Ty.part, tot.1, fieldTotal, children_total child childTotal head rest, Bool.and_self]

theorem sumOf_parts_total (child : Nat → Ty) (childTotal : ∀ c, (child c).total = true) :
    {ctors : List (List Nat)} → (list : FieldList ctors) → list.total = true →
      (Ty.sumOf (list.parts child)).total = true
  | _, .nil, _ => rfl
  | kids :: _, .cons field .nil, total =>
      part_total child childTotal (Bool.and_eq_true_iff.mp total).1 kids
  | kids :: _ :: _, .cons field (.cons next rest), total => by
      have both := Bool.and_eq_true_iff.mp total
      simp only [FieldList.parts, Ty.sumOf, tot.2.1, part_total child childTotal both.1 kids,
        sumOf_parts_total child childTotal (.cons next rest) both.2, Bool.and_self]

theorem fields_at_total : {children : Children} → (fields : Fields children) → fields.total = true →
    (s : Nat) → (fields.at s).total = true
  | _, .nil, _, _ => rfl
  | _, .cons _ _, total, 0 => (Bool.and_eq_true_iff.mp total).1
  | _, .cons _ tail, total, s + 1 => fields_at_total tail (Bool.and_eq_true_iff.mp total).2 s

theorem layerOver_total (child : Nat → Ty) (childTotal : ∀ c, (child c).total = true)
    {children : Children} (fields : Fields children) (total : fields.total = true) (s : Nat) :
    (fields.layerOver child s).total = true :=
  sumOf_parts_total child childTotal (fields.at s) (fields_at_total fields total s)

theorem ite_pure {Δ : Ctx} {c x : Val Δ .bool} (pc : Core.Pure c) (px : Core.Pure x) :
    Core.Pure (Phrase.ite c x (.bool false)) := by
  simp only [Core.Pure, Phrase.admitted, pc, px, Bool.and_self]

theorem fst_pure {Δ : Ctx} {A B : Ty} {x : Val Δ (.product A B)} (hA : A.total = true)
    (hB : B.total = true) (px : Core.Pure x) : Core.Pure (Phrase.projectFirst x) := by
  simp only [Core.Pure, Phrase.admitted, hA, hB, px, Bool.and_self]

theorem snd_pure {Δ : Ctx} {A B : Ty} {x : Val Δ (.product A B)} (hA : A.total = true)
    (hB : B.total = true) (px : Core.Pure x) : Core.Pure (Phrase.projectSecond x) := by
  simp only [Core.Pure, Phrase.admitted, hA, hB, px, Bool.and_self]

theorem childrenSame_admits (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c))
    (totalA : ∀ c, (childA c).total = true) (totalB : ∀ c, (childB c).total = true)
    (relAdmits : ∀ c, Admits (rel c)) :
    (head : Nat) → (rest : List Nat) → Admits (childrenSame childA childB rel head rest)
  | head, [] => relAdmits head
  | head, next :: rest => fun _x _y px py =>
      ite_pure
        (relAdmits head _ _ (fst_pure (totalA head) (children_total childA totalA next rest) px)
          (fst_pure (totalB head) (children_total childB totalB next rest) py))
        (childrenSame_admits childA childB rel totalA totalB relAdmits next rest _ _
          (snd_pure (totalA head) (children_total childA totalA next rest) px)
          (snd_pure (totalB head) (children_total childB totalB next rest) py))

theorem partSame_admits (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c))
    (totalA : ∀ c, (childA c).total = true) (totalB : ∀ c, (childB c).total = true)
    (relAdmits : ∀ c, Admits (rel c)) {field : Ty} (fieldTotal : field.total = true)
    {same : Same field field} (sameAdmits : Admits same) :
    (kids : List Nat) → Admits (partSame childA childB rel same kids)
  | [] => sameAdmits
  | head :: rest => fun _x _y px py =>
      ite_pure
        (sameAdmits _ _ (fst_pure fieldTotal (children_total childA totalA head rest) px)
          (fst_pure fieldTotal (children_total childB totalB head rest) py))
        (childrenSame_admits childA childB rel totalA totalB relAdmits head rest _ _
          (snd_pure fieldTotal (children_total childA totalA head rest) px)
          (snd_pure fieldTotal (children_total childB totalB head rest) py))

def FieldsAdmit : {ctors : List (List Nat)} → (list : FieldList ctors) → FieldsSame list → Prop
  | _, .nil, _ => True
  | _, .cons _ rest, same => Admits same.1 ∧ FieldsAdmit rest same.2

theorem layerSame_admits (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c))
    (totalA : ∀ c, (childA c).total = true) (totalB : ∀ c, (childB c).total = true)
    (relAdmits : ∀ c, Admits (rel c)) :
    {ctors : List (List Nat)} → (list : FieldList ctors) → list.total = true →
      (same : FieldsSame list) → FieldsAdmit list same →
      Admits (layerSame childA childB rel list same)
  | _, .nil, _, _, _ => fun _ _ _ _ => rfl
  | kids :: _, .cons _ .nil, total, _same, admit =>
      partSame_admits childA childB rel totalA totalB relAdmits (Bool.and_eq_true_iff.mp total).1
        admit.1 kids
  | kids :: _ :: _, .cons _ (.cons next rest), total, same, admit =>
      sumSame_admits
        (part_total childA totalA (Bool.and_eq_true_iff.mp total).1 kids)
        (part_total childB totalB (Bool.and_eq_true_iff.mp total).1 kids)
        (sumOf_parts_total childA totalA (.cons next rest) (Bool.and_eq_true_iff.mp total).2)
        (sumOf_parts_total childB totalB (.cons next rest) (Bool.and_eq_true_iff.mp total).2)
        (partSame_admits childA childB rel totalA totalB relAdmits (Bool.and_eq_true_iff.mp total).1
          admit.1 kids)
        (layerSame_admits childA childB rel totalA totalB relAdmits (.cons next rest)
          (Bool.and_eq_true_iff.mp total).2 same.2 admit.2)

theorem relAt_admits (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m c : Nat) → Admits (relAt children fields sortOf m c)
  | _, 0, _ => fun _ _ _ _ => rfl
  | _, _ + 1, 0 => fun _ _ px py => Bool.and_eq_true_iff.mpr ⟨px, py⟩
  | sortOf, m + 1, c + 1 => relAt_admits children fields (fun c => sortOf (c + 1)) m c

theorem valAt_pure (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m s : Nat) → {Δ : Ctx} →
      (good : Val Δ (.arrow (.data children fields (sortOf s)) .bool)) → Core.Pure good →
      Core.Pure (valAt children fields sortOf m s good)
  | _, 0, _, _, _, _ => rfl
  | _, _ + 1, 0, _, _, pure => pure
  | sortOf, m + 1, s + 1, _, good, pure => valAt_pure children fields (fun c => sortOf (c + 1)) m s good pure


theorem assemble_pure (child : Nat → Ty) {Δ : Ctx} :
    {children : Children} → (fields : Fields children) → (result : Nat → Ty) →
      (per : (s : Nat) → Val Δ (.arrow (fields.layerOver child s) (result s))) →
      (∀ s, Core.Pure (per s)) → Core.Pure (assemble child fields result per)
  | _, .nil, _, _, _ => rfl
  | _, .cons _ .nil, _, _, pure => pure 0
  | _, .cons _ (.cons next rest), result, per, pure =>
      Bool.and_eq_true_iff.mpr ⟨pure 0,
        assemble_pure child (.cons next rest) (fun s => result (s + 1)) (fun s => per (s + 1))
          fun s => pure (s + 1)⟩

theorem dataInner_pure (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    (s : Nat) {Δ : Ctx} :
    Core.Pure (Phrase.lam (context := fields.layerOver (ResultChild children fields) s :: Δ)
      (layerSame _ (.data children fields) (relAt children fields id children.length)
        (fields.at s) (same s) bound1 (.unroll bound0 ⟨rfl⟩))) := by
  have totalA := results_total total id children.length
  have totalB : ∀ c, (Ty.data children fields c).total = true := fun _ => total
  refine Bool.and_eq_true_iff.mpr ⟨total, Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩⟩
  exact layerSame_admits _ _ (relAt children fields id children.length) totalA totalB
    (relAt_admits children fields id children.length) (fields.at s) (fields_at_total fields total s)
    (same s) (admit s) _ _ (layerOver_total _ totalA fields total s)
    (Bool.and_eq_true_iff.mpr ⟨layerOver_total _ totalB fields total s, total⟩)

theorem dataPer_pure (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    (s : Nat) {Δ : Ctx} : Core.Pure (dataPer children fields same s (Δ := Δ)) := by
  have totalA := results_total total id children.length
  have totalB : ∀ c, (Ty.data children fields c).total = true := fun _ => total
  refine Bool.and_eq_true_iff.mpr ⟨layerOver_total _ totalA fields total s,
    Bool.and_eq_true_iff.mpr ⟨totalA s, ?_⟩⟩
  refine valAt_pure children fields id children.length s _ ?_
  refine Bool.and_eq_true_iff.mpr ⟨total, Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩⟩
  exact layerSame_admits _ _ (relAt children fields id children.length) totalA totalB
    (relAt_admits children fields id children.length) (fields.at s) (fields_at_total fields total s)
    (same s) (admit s) _ _ (layerOver_total _ totalA fields total s)
    (Bool.and_eq_true_iff.mpr ⟨layerOver_total _ totalB fields total s, total⟩)

theorem dataAlgebra_pure (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    {Δ : Ctx} : Core.Pure (dataAlgebra children fields same (Δ := Δ)) :=
  assemble_pure _ fields _ _ fun s => dataPer_pure children fields total same admit s

theorem dataFold_pure (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    (sort : Nat) {Δ : Ctx} (x : Val Δ (.data children fields sort)) (px : Core.Pure x) :
    Core.Pure (Phrase.fold (results := results children fields id children.length)
      (dataAlgebra children fields same) x ⟨rfl⟩) :=
  Bool.and_eq_true_iff.mpr ⟨results_total total id children.length sort,
    Bool.and_eq_true_iff.mpr ⟨dataAlgebra_pure children fields total same admit, px⟩⟩

theorem dataSame_admits (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    (sort : Nat) : Admits (dataSame children fields same sort) := fun x _ px py =>
  relAt_admits children fields id children.length sort _ _
    (dataFold_pure children fields total same admit sort x px) py

theorem tensorBody_pure (shape : Shape) {element : Ty} (total : element.total = true)
    {same : Same element element} (admits : Admits same) {Γ : Ctx} :
    Core.Pure (tensorBody shape same (Γ := Γ)) := by
  have entry : ∀ {Γ : Ctx} (tensor : Val Γ (.tensor shape element)) (index : Val Γ (.index shape)),
      Core.Pure tensor → Core.Pure index → Core.Pure (Phrase.tensorIndex tensor index) :=
    fun _ _ pt pi => Bool.and_eq_true_iff.mpr ⟨pt, pi⟩
  simp only [tensorBody, Core.Pure, Phrase.admitted, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals first
    | rfl
    | trivial
    | exact total
    | (refine admits _ _ (entry _ _ ?_ ?_) (entry _ _ ?_ ?_) <;> first | exact total | rfl)

theorem tensorSame_admits (shape : Shape) {element : Ty} (total : element.total = true)
    {same : Same element element} (admits : Admits same) : Admits (tensorSame shape same) :=
  fun x y px py => bind2_pure x y _ total total px py (tensorBody_pure shape total admits)

mutual

theorem same_admits : {key : Ty} → (keyType : Key key) → Admits (same keyType)
  | _, .unit => fun _ _ _ _ => rfl
  | _, .bool => fun _ _ px py => by
      simp only [same, Core.Pure, Phrase.admitted] at px py ⊢
      simp only [px, py, Bool.and_self]
  | _, .nat => fun _ _ px py => Bool.and_eq_true_iff.mpr ⟨px, py⟩
  | _, .index _ => fun _ _ px py => Bool.and_eq_true_iff.mpr ⟨px, py⟩
  | _, .product leftKey rightKey => fun _ _ px py =>
      ite_pure
        (same_admits leftKey _ _ (fst_pure leftKey.total rightKey.total px)
          (fst_pure leftKey.total rightKey.total py))
        (same_admits rightKey _ _ (snd_pure leftKey.total rightKey.total px)
          (snd_pure leftKey.total rightKey.total py))
  | _, .sum leftKey rightKey =>
      sumSame_admits leftKey.total leftKey.total rightKey.total rightKey.total
        (same_admits leftKey) (same_admits rightKey)
  | _, .tensor shape element => tensorSame_admits shape element.total (same_admits element)
  | _, .data (children := children) (fields := fields) sort keys =>
      dataSame_admits children fields keys.total (fieldsSame keys) (fieldsSame_admit keys) sort

theorem fieldsSame_admit : {children : Children} → {fields : Fields children} →
    (keys : KeyFields fields) → (s : Nat) → FieldsAdmit (fields.at s) (fieldsSame keys s)
  | _, _, .nil, _ => trivial
  | _, _, .cons head _, 0 => fieldListSame_admit head
  | _, _, .cons _ tail, s + 1 => fieldsSame_admit tail s

theorem fieldListSame_admit : {ctors : List (List Nat)} → {list : FieldList ctors} →
    (keys : KeyFieldList list) → FieldsAdmit list (fieldListSame keys)
  | _, _, .nil => trivial
  | _, _, .cons key rest => ⟨same_admits key, fieldListSame_admit rest⟩

end


section Eval
variable (base : Base)

def Decides {A B : Ty} (s : Same A B) (R : A.denote base → B.denote base → Prop) : Prop :=
  ∀ {Δ : Ctx} (x : Val Δ A) (y : Val Δ B) (px : Core.Pure x) (py : Core.Pure y)
    (p : Core.Pure (s x y)) (env : Env base Δ),
    (s x y).eval base p env = true ↔ R (x.eval base px env) (y.eval base py env)

theorem bind2_eval {Γ : Ctx} {A B : Ty} (a : Val Γ A) (b : Val Γ B) (body : Val (B :: A :: Γ) .bool)
    (p : Core.Pure (bind2 a b body)) (pa : Core.Pure a) (pb : Core.Pure b) (pbody : Core.Pure body)
    (env : Env base Γ) :
    (bind2 a b body).eval base p env =
      body.eval base pbody (b.eval base pb env, (a.eval base pa env, env)) := by
  simp only [bind2, phrase_eval]

theorem ite_false_eval {Δ : Ctx} (c x : Val Δ .bool) (p : Core.Pure (Phrase.ite c x (.bool false)))
    (pc : Core.Pure c) (px : Core.Pure x) (env : Env base Δ) :
    (Phrase.ite c x (.bool false)).eval base p env = true ↔
      c.eval base pc env = true ∧ x.eval base px env = true := by
  simp only [phrase_eval]
  cases c.eval base pc env <;> simp [LiteralForm.denote]

def SumRel {A A' B B' : Ty} (RL : A.denote base → A'.denote base → Prop)
    (RR : B.denote base → B'.denote base → Prop) :
    (Ty.sum A B).denote base → (Ty.sum A' B').denote base → Prop
  | .inl a, .inl a' => RL a a'
  | .inr b, .inr b' => RR b b'
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

theorem sumSame_decides {A A' B B' : Ty} {left : Same A A'} {right : Same B B'}
    {RL : A.denote base → A'.denote base → Prop} {RR : B.denote base → B'.denote base → Prop}
    (hA : A.total = true) (hA' : A'.total = true) (hB : B.total = true) (hB' : B'.total = true)
    (pl : Admits left) (pr : Admits right) (cl : Decides base left RL) (cr : Decides base right RR) :
    Decides base (sumSame left right) (SumRel base RL RR) := by
  intro Δ x y px py p env
  have l := pl (Δ := A' :: A :: Ty.sum A' B' :: Ty.sum A B :: Δ) bound1 bound0 hA hA'
  have r := pr (Δ := B' :: B :: Ty.sum A' B' :: Ty.sum A B :: Δ) bound1 bound0 hB hB'
  have pbody : Core.Pure (Phrase.valueSumCases (bound1 (Γ := Δ) (A := Ty.sum A B) (B := Ty.sum A' B'))
      (.valueSumCases bound1 (left bound1 bound0) (.bool false))
      (.valueSumCases bound1 (.bool false) (right bound1 bound0))) := by
    simp only [Core.Pure, Phrase.admitted, tot.2.1, hA, hA', hB, hB', Bool.and_self] at l r ⊢
    try simp [l, r]
  unfold sumSame
  rw [bind2_eval base _ _ _ p px py pbody]
  simp only [phrase_eval]
  cases x.eval base px env <;> cases y.eval base py env <;>
    simp only [SumRel, Var.get] <;>
    first
    | simp [LiteralForm.denote]
    | (rw [cl bound1 bound0 (by exact hA) (by exact hA')]; simp [phrase_eval, Var.get])
    | (rw [cr bound1 bound0 (by exact hB) (by exact hB')]; simp [phrase_eval, Var.get])

def ChildrenRel (childA childB : Nat → Ty)
    (rel : (c : Nat) → (childA c).denote base → (childB c).denote base → Prop) :
    (head : Nat) → (rest : List Nat) →
      (Ty.children childA head rest).denote base → (Ty.children childB head rest).denote base → Prop
  | head, [] => rel head
  | head, next :: rest => fun a b => rel head a.1 b.1 ∧ ChildrenRel childA childB rel next rest a.2 b.2

theorem childrenSame_decides (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c))
    (totalA : ∀ c, (childA c).total = true) (totalB : ∀ c, (childB c).total = true)
    (relAdmits : ∀ c, Admits (rel c))
    (R : (c : Nat) → (childA c).denote base → (childB c).denote base → Prop)
    (relDecides : ∀ c, Decides base (rel c) (R c)) :
    (head : Nat) → (rest : List Nat) →
      Decides base (childrenSame childA childB rel head rest) (ChildrenRel base childA childB R head rest)
  | head, [] => relDecides head
  | head, next :: rest => fun x y px py p env => by
      have hA := children_total childA totalA next rest
      have hB := children_total childB totalB next rest
      have pf := relAdmits head _ _ (fst_pure (totalA head) hA px) (fst_pure (totalB head) hB py)
      have ps := childrenSame_admits childA childB rel totalA totalB relAdmits next rest _ _
        (snd_pure (totalA head) hA px) (snd_pure (totalB head) hB py)
      simp only [childrenSame]
      rw [ite_false_eval base _ _ p pf ps,
        relDecides head _ _ (fst_pure (totalA head) hA px) (fst_pure (totalB head) hB py),
        childrenSame_decides childA childB rel totalA totalB relAdmits R relDecides next rest _ _
          (snd_pure (totalA head) hA px) (snd_pure (totalB head) hB py)]
      simp only [phrase_eval, ChildrenRel]

def PartRel (childA childB : Nat → Ty)
    (rel : (c : Nat) → (childA c).denote base → (childB c).denote base → Prop) (field : Ty) :
    (kids : List Nat) →
      (Ty.part childA kids field).denote base → (Ty.part childB kids field).denote base → Prop
  | [] => fun a b => a = b
  | head :: rest => fun a b => a.1 = b.1 ∧ ChildrenRel base childA childB rel head rest a.2 b.2

theorem partSame_decides (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c))
    (totalA : ∀ c, (childA c).total = true) (totalB : ∀ c, (childB c).total = true)
    (relAdmits : ∀ c, Admits (rel c))
    (R : (c : Nat) → (childA c).denote base → (childB c).denote base → Prop)
    (relDecides : ∀ c, Decides base (rel c) (R c)) {field : Ty} (fieldTotal : field.total = true)
    {same : Same field field} (sameAdmits : Admits same) (sameDecides : Decides base same Eq) :
    (kids : List Nat) → Decides base (partSame childA childB rel same kids) (PartRel base childA childB R field kids)
  | [] => sameDecides
  | head :: rest => fun x y px py p env => by
      have hA := children_total childA totalA head rest
      have hB := children_total childB totalB head rest
      have pf := sameAdmits _ _ (fst_pure fieldTotal hA px) (fst_pure fieldTotal hB py)
      have ps := childrenSame_admits childA childB rel totalA totalB relAdmits head rest _ _
        (snd_pure fieldTotal hA px) (snd_pure fieldTotal hB py)
      simp only [partSame]
      rw [ite_false_eval base _ _ p pf ps,
        sameDecides _ _ (fst_pure fieldTotal hA px) (fst_pure fieldTotal hB py),
        childrenSame_decides base childA childB rel totalA totalB relAdmits R relDecides head rest _ _
          (snd_pure fieldTotal hA px) (snd_pure fieldTotal hB py)]
      simp only [phrase_eval, PartRel]

def FieldsDecide : {ctors : List (List Nat)} → (list : FieldList ctors) → FieldsSame list → Prop
  | _, .nil, _ => True
  | _, .cons _ rest, same => Decides base same.1 Eq ∧ FieldsDecide rest same.2

def LayerRel (childA childB : Nat → Ty)
    (rel : (c : Nat) → (childA c).denote base → (childB c).denote base → Prop) :
    {ctors : List (List Nat)} → (list : FieldList ctors) →
      (Ty.sumOf (list.parts childA)).denote base → (Ty.sumOf (list.parts childB)).denote base → Prop
  | _, .nil => fun _ _ => True
  | kids :: _, .cons field .nil => PartRel base childA childB rel field kids
  | kids :: _ :: _, .cons field (.cons next rest) =>
      SumRel base (PartRel base childA childB rel field kids) (LayerRel childA childB rel (.cons next rest))

theorem layerSame_decides (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c))
    (totalA : ∀ c, (childA c).total = true) (totalB : ∀ c, (childB c).total = true)
    (relAdmits : ∀ c, Admits (rel c))
    (R : (c : Nat) → (childA c).denote base → (childB c).denote base → Prop)
    (relDecides : ∀ c, Decides base (rel c) (R c)) :
    {ctors : List (List Nat)} → (list : FieldList ctors) → (total : list.total = true) →
      (same : FieldsSame list) → FieldsAdmit list same → FieldsDecide base list same →
      Decides base (layerSame childA childB rel list same) (LayerRel base childA childB R list)
  | _, .nil, _, _, _, _ => fun _ _ _ _ _ _ => by simp [layerSame, phrase_eval, LiteralForm.denote, LayerRel]
  | kids :: _, .cons _ .nil, total, same, admit, decide =>
      partSame_decides base childA childB rel totalA totalB relAdmits R relDecides
        (Bool.and_eq_true_iff.mp total).1 admit.1 decide.1 kids
  | kids :: _ :: _, .cons _ (.cons next rest), total, same, admit, decide =>
      sumSame_decides base
        (part_total childA totalA (Bool.and_eq_true_iff.mp total).1 kids)
        (part_total childB totalB (Bool.and_eq_true_iff.mp total).1 kids)
        (sumOf_parts_total childA totalA (.cons next rest) (Bool.and_eq_true_iff.mp total).2)
        (sumOf_parts_total childB totalB (.cons next rest) (Bool.and_eq_true_iff.mp total).2)
        (partSame_admits childA childB rel totalA totalB relAdmits (Bool.and_eq_true_iff.mp total).1
          admit.1 kids)
        (layerSame_admits childA childB rel totalA totalB relAdmits (.cons next rest)
          (Bool.and_eq_true_iff.mp total).2 same.2 admit.2)
        (partSame_decides base childA childB rel totalA totalB relAdmits R relDecides
          (Bool.and_eq_true_iff.mp total).1 admit.1 decide.1 kids)
        (layerSame_decides childA childB rel totalA totalB relAdmits R relDecides (.cons next rest)
          (Bool.and_eq_true_iff.mp total).2 same.2 admit.2 decide.2)

end Eval


section Data
variable (base : Base)

def RelAt (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m c : Nat) →
      ((results children fields sortOf m).getD c .unit).denote base →
      (Ty.data children fields (sortOf c)).denote base → Prop
  | _, 0, _ => fun _ _ => False
  | _, _ + 1, 0 => fun g x => g x = true
  | sortOf, m + 1, c + 1 => RelAt children fields (fun c => sortOf (c + 1)) m c

theorem relAt_decides (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m c : Nat) →
      Decides base (relAt children fields sortOf m c) (RelAt base children fields sortOf m c)
  | _, 0, _ => fun _ _ _ _ _ _ => by simp [relAt, RelAt, phrase_eval, LiteralForm.denote]
  | _, _ + 1, 0 => fun _ _ _ _ _ _ => by simp only [relAt, RelAt, phrase_eval]; exact Iff.rfl
  | sortOf, m + 1, c + 1 => relAt_decides children fields (fun c => sortOf (c + 1)) m c

def ValAt (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m s : Nat) →
      (Ty.arrow (.data children fields (sortOf s)) .bool).denote base →
      ((results children fields sortOf m).getD s .unit).denote base
  | _, 0, _, _ => ()
  | _, _ + 1, 0, good => good
  | sortOf, m + 1, s + 1, good => ValAt children fields (fun c => sortOf (c + 1)) m s good

theorem valAt_eval (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m s : Nat) → {Δ : Ctx} →
      (good : Val Δ (.arrow (.data children fields (sortOf s)) .bool)) → (pg : Core.Pure good) →
      (p : Core.Pure (valAt children fields sortOf m s good)) → (env : Env base Δ) →
      (valAt children fields sortOf m s good).eval base p env =
        ValAt base children fields sortOf m s (good.eval base pg env)
  | _, 0, _, _, _, _, _, _ => by simp only [valAt, phrase_eval, ValAt]; rfl
  | _, _ + 1, 0, _, _, _, _, _ => rfl
  | sortOf, m + 1, s + 1, _, good, pg, p, env =>
      valAt_eval children fields (fun c => sortOf (c + 1)) m s good pg p env

theorem relAt_valAt (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m s : Nat) →
      (good : (Ty.arrow (.data children fields (sortOf s)) .bool).denote base) →
      (x : (Ty.data children fields (sortOf s)).denote base) →
      (RelAt base children fields sortOf m s (ValAt base children fields sortOf m s good) x ↔
        s < m ∧ good x = true)
  | _, 0, _, _, _ => by simp [RelAt]
  | _, _ + 1, 0, _, _ => by simp [RelAt, ValAt]
  | sortOf, m + 1, s + 1, good, x => by
      rw [show RelAt base children fields sortOf (m + 1) (s + 1)
          (ValAt base children fields sortOf (m + 1) (s + 1) good) x =
        RelAt base children fields (fun c => sortOf (c + 1)) m s
          (ValAt base children fields (fun c => sortOf (c + 1)) m s good) x from rfl,
        relAt_valAt children fields (fun c => sortOf (c + 1)) m s good x]
      exact and_congr_left' (by omega)

theorem assemble_algebraAt (child : Nat → Ty) {Δ : Ctx} (env : Env base Δ) :
    {children : Children} → (fields : Fields children) → (result : Nat → Ty) →
      (per : (s : Nat) → Val Δ (.arrow (fields.layerOver child s) (result s))) →
      (pp : ∀ s, Core.Pure (per s)) → (p : Core.Pure (assemble child fields result per)) →
      (s : Nat) → (x : (fields.layerOver child s).denote base) →
      Fields.algebraAt base child fields result ((assemble child fields result per).eval base p env) s x =
        (per s).eval base (pp s) env x
  | _, .nil, _, _, _, _, _, x => x.1.elim0
  | _, .cons _ .nil, _, _, _, _, 0, _ => rfl
  | _, .cons _ .nil, _, _, _, _, _ + 1, x => x.1.elim0
  | _, .cons head (.cons next rest), result, per, _, p, 0, x => by
      show Fields.algebraAt base child (.cons head (.cons next rest)) result (Phrase.eval base (Phrase.pair (per 0)
        (assemble child (.cons next rest) (fun s => result (s + 1)) fun s => per (s + 1))) p env) 0 x = _
      simp only [phrase_eval]
      rfl
  | _, .cons head (.cons next rest), result, per, pp, p, s + 1, x => by
      show Fields.algebraAt base child (.cons head (.cons next rest)) result (Phrase.eval base (Phrase.pair (per 0)
        (assemble child (.cons next rest) (fun s => result (s + 1)) fun s => per (s + 1))) p env) (s + 1) x = _
      simp only [phrase_eval]
      exact assemble_algebraAt child env (.cons next rest) (fun s => result (s + 1))
        (fun s => per (s + 1)) (fun s => pp (s + 1)) _ s x

end Data


section Layer
variable (base : Base) (childA childB : Nat → Ty)
  (R : (c : Nat) → (childA c).denote base → (childB c).denote base → Prop)

theorem childrenRel_childrenOf :
    (head : Nat) → (rest : List Nat) →
      (ka : (j : Fin (head :: rest).length) → (childA ((head :: rest).get j)).denote base) →
      (kb : (j : Fin (head :: rest).length) → (childB ((head :: rest).get j)).denote base) →
      (ChildrenRel base childA childB R head rest (Ty.childrenOf base childA head rest ka)
          (Ty.childrenOf base childB head rest kb) ↔ ∀ j, R _ (ka j) (kb j))
  | head, [], ka, kb => by
      constructor
      · intro holds j
        match j with
        | ⟨0, _⟩ => exact holds
      · intro holds
        exact holds ⟨0, Nat.succ_pos _⟩
  | head, next :: rest, ka, kb => by
      show R head (ka ⟨0, Nat.succ_pos _⟩) (kb ⟨0, Nat.succ_pos _⟩) ∧
          ChildrenRel base childA childB R next rest
            (Ty.childrenOf base childA next rest fun j => ka ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
            (Ty.childrenOf base childB next rest fun j => kb ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ↔ _
      rw [childrenRel_childrenOf next rest]
      constructor
      · rintro ⟨first, later⟩ j
        match j with
        | ⟨0, _⟩ => exact first
        | ⟨k + 1, bound⟩ => exact later ⟨k, Nat.lt_of_succ_lt_succ bound⟩
      · intro holds
        exact ⟨holds ⟨0, Nat.succ_pos _⟩,
          fun j => holds ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩

theorem partRel_closePart (field : Ty) (kids : List Nat) (f f' : field.denote base)
    (ka : (j : Fin kids.length) → (childA (kids.get j)).denote base)
    (kb : (j : Fin kids.length) → (childB (kids.get j)).denote base)
    (cs : (j : Fin kids.length) → (childB (kids.get j)).denote base)
    (hR : ∀ j x, R _ (ka j) x ↔ cs j = x) :
    PartRel base childA childB R field kids (Ty.closePart base childA kids field (f, ka))
        (Ty.closePart base childB kids field (f', kb)) ↔ (f, cs) = (f', kb) := by
  cases kids with
  | nil =>
      show f = f' ↔ _
      constructor
      · intro same
        exact Prod.ext same (funext fun j => j.elim0)
      · intro same
        exact congrArg Prod.fst same
  | cons head rest =>
      show f = f' ∧ ChildrenRel base childA childB R head rest
          (Ty.childrenOf base childA head rest ka) (Ty.childrenOf base childB head rest kb) ↔ _
      rw [childrenRel_childrenOf, Prod.mk.injEq, funext_iff]
      exact and_congr Iff.rfl (forall_congr' fun j => hR j (kb j))

theorem sigma_differ {n : Nat} {β : Fin n → Type} {i j : Nat} {h : i < n} {h' : j < n}
    (differ : i ≠ j) {x : β ⟨i, h⟩} {y : β ⟨j, h'⟩} :
    ((⟨⟨i, h⟩, x⟩ : Sigma β) = ⟨⟨j, h'⟩, y⟩) ↔ False := by
  rw [Sigma.mk.injEq, Fin.mk.injEq]
  exact ⟨fun same => differ same.1, False.elim⟩

theorem layerRel_closeLayer :
    {ctors : List (List Nat)} → (list : FieldList ctors) →
      (la : Σ ctor : Fin ctors.length, list.fieldDenote base ctor.val ×
        ((j : Fin (ctors.get ctor).length) → (childA ((ctors.get ctor).get j)).denote base)) →
      (lb : Σ ctor : Fin ctors.length, list.fieldDenote base ctor.val ×
        ((j : Fin (ctors.get ctor).length) → (childB ((ctors.get ctor).get j)).denote base)) →
      (cs : (j : Fin (ctors.get la.1).length) → (childB ((ctors.get la.1).get j)).denote base) →
      (∀ j x, R _ (la.2.2 j) x ↔ cs j = x) →
      (LayerRel base childA childB R list (FieldList.closeLayer base childA list la)
          (FieldList.closeLayer base childB list lb) ↔
        (⟨la.1, la.2.1, cs⟩ : Σ ctor : Fin ctors.length, list.fieldDenote base ctor.val ×
          ((j : Fin (ctors.get ctor).length) → (childB ((ctors.get ctor).get j)).denote base)) = lb)
  | _, .nil, la, _, _, _ => la.1.elim0
  | kids :: _, .cons field .nil, ⟨⟨0, _⟩, f, ka⟩, ⟨⟨0, _⟩, f', kb⟩, cs, hR => by
      show PartRel base childA childB R field kids (Ty.closePart base childA kids field (f, ka))
        (Ty.closePart base childB kids field (f', kb)) ↔ _
      rw [partRel_closePart base childA childB R field kids f f' ka kb cs hR]
      simp
  | _ :: _, .cons _ .nil, ⟨⟨_ + 1, bound⟩, _, _⟩, _, _, _ =>
      absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | _ :: _, .cons _ .nil, ⟨⟨0, _⟩, _, _⟩, ⟨⟨_ + 1, bound⟩, _, _⟩, _, _ =>
      absurd (Nat.lt_of_succ_lt_succ bound) (Nat.not_lt_zero _)
  | kids :: _ :: _, .cons field (.cons next rest), ⟨⟨0, _⟩, f, ka⟩, ⟨⟨0, _⟩, f', kb⟩, cs, hR => by
      show PartRel base childA childB R field kids (Ty.closePart base childA kids field (f, ka))
        (Ty.closePart base childB kids field (f', kb)) ↔ _
      rw [partRel_closePart base childA childB R field kids f f' ka kb cs hR]
      dsimp only
      rw [Sigma.mk.injEq]
      simp
  | kids :: _ :: _, .cons field (.cons next rest), ⟨⟨0, _⟩, f, ka⟩, ⟨⟨_ + 1, _⟩, f', kb⟩, cs, hR => by
      show False ↔ _
      exact (sigma_differ (by omega)).symm
  | kids :: _ :: _, .cons field (.cons next rest), ⟨⟨_ + 1, _⟩, f, ka⟩, ⟨⟨0, _⟩, f', kb⟩, cs, hR => by
      show False ↔ _
      exact (sigma_differ (by omega)).symm
  | kids :: other :: others, .cons field (.cons next rest), ⟨⟨c + 1, hc⟩, f, ka⟩,
      ⟨⟨c' + 1, hc'⟩, f', kb⟩, cs, hR => by
      show LayerRel base childA childB R (.cons next rest)
        (FieldList.closeLayer base childA (.cons next rest) ⟨⟨c, Nat.lt_of_succ_lt_succ hc⟩, f, ka⟩)
        (FieldList.closeLayer base childB (.cons next rest) ⟨⟨c', Nat.lt_of_succ_lt_succ hc'⟩, f', kb⟩) ↔ _
      rw [layerRel_closeLayer (.cons next rest) ⟨⟨c, Nat.lt_of_succ_lt_succ hc⟩, f, ka⟩
        ⟨⟨c', Nat.lt_of_succ_lt_succ hc'⟩, f', kb⟩ cs hR]
      dsimp only
      rw [Sigma.mk.injEq, Sigma.mk.injEq, Fin.mk.injEq, Fin.mk.injEq]
      constructor <;> rintro ⟨same, rest⟩ <;> exact ⟨by omega, rest⟩

theorem fields_layerRel_closeLayer :
    {children : Children} → (fields : Fields children) → (s : Nat) →
      (la : Probability.Tree.Layer (Children.signature children)
        (fun sort ctor => fields.fieldDenote base sort ctor.val)
        (fun sort => (childA sort).denote base) s) →
      (lb : Probability.Tree.Layer (Children.signature children)
        (fun sort ctor => fields.fieldDenote base sort ctor.val)
        (fun sort => (childB sort).denote base) s) →
      (cs : (j : Fin ((Children.signature children).arity s la.1)) →
        (childB ((Children.signature children).childSort s la.1 j)).denote base) →
      (∀ j x, R _ (la.2.2 j) x ↔ cs j = x) →
      (LayerRel base childA childB R (fields.at s) (Fields.closeLayer base childA fields s la)
          (Fields.closeLayer base childB fields s lb) ↔
        (⟨la.1, la.2.1, cs⟩ : Probability.Tree.Layer (Children.signature children)
          (fun sort ctor => fields.fieldDenote base sort ctor.val)
          (fun sort => (childB sort).denote base) s) = lb)
  | _, .nil, _, la, _, _, _ => la.1.elim0
  | _, .cons head _, 0, la, lb, cs, hR => layerRel_closeLayer base childA childB R head la lb cs hR
  | _, .cons _ tail, s + 1, la, lb, cs, hR => fields_layerRel_closeLayer tail s la lb cs hR

end Layer


section Tree
variable (base : Base)

theorem ctors_lt : (children : Children) → (s : Nat) → 0 < (Children.ctors children s).length →
    s < children.length
  | [], _, positive => absurd positive (Nat.lt_irrefl 0)
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: rest, s + 1, positive => Nat.succ_lt_succ (ctors_lt rest s positive)

theorem dataPer_eval (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    (s : Nat) {Δ : Ctx} (p : Core.Pure (dataPer children fields same s (Δ := Δ))) (env : Env base Δ)
    (layer : (fields.layerOver (ResultChild children fields) s).denote base) :
    (dataPer children fields same s).eval base p env layer =
      ValAt base children fields id children.length s (fun other =>
        (layerSame _ (.data children fields) (relAt children fields id children.length)
          (fields.at s) (same s) bound1 (.unroll bound0 ⟨rfl⟩)).eval base
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
            (dataInner_pure children fields total same admit s (Δ := Δ))).2).2
          (other, (layer, env))) := by
  show (Phrase.lam (valAt children fields id children.length s
    (.lam (layerSame _ (.data children fields) (relAt children fields id children.length)
      (fields.at s) (same s) bound1 (.unroll bound0 ⟨rfl⟩))))).eval base p env layer = _
  simp only [phrase_eval]
  rw [valAt_eval base children fields id children.length s _
    (dataInner_pure children fields total same admit s)]
  simp only [phrase_eval]
  rfl

theorem data_tree (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    (decide : ∀ s, FieldsDecide base (fields.at s) (same s)) {Δ : Ctx} (env : Env base Δ)
    (algebra : (Fields.algebraOver (ResultChild children fields) fields
      (fun s => (results children fields id children.length).getD s .unit)).denote base)
    (reads : ∀ s x, Fields.algebraAt base (ResultChild children fields) fields
      (fun s => (results children fields id children.length).getD s .unit) algebra s x =
        (dataPer children fields same s).eval base (dataPer_pure children fields total same admit s) env x)
    {s : Nat}
    (t t' : (Ty.data children fields s).denote base) :
    RelAt base children fields id children.length s
        (Probability.Tree.fold (Result := fun sort => ((results children fields id children.length).getD sort .unit).denote base)
          (fun sort layer =>
            Fields.algebraAt base (ResultChild children fields) fields
              (fun s => (results children fields id children.length).getD s .unit)
              algebra sort
              (Fields.closeLayer base (ResultChild children fields) fields sort layer)) t) t' ↔
      t = t' := by
  have totalA := results_total total id children.length
  have totalB : ∀ c, (Ty.data children fields c).total = true := fun _ => total
  induction t with
  | @node sort ctor field kids induction =>
      rw [Probability.Tree.fold, reads]
      rw [dataPer_eval base children fields total same admit sort, relAt_valAt]
      have pos : sort < children.length :=
        ctors_lt children sort (Nat.lt_of_le_of_lt (Nat.zero_le _) ctor.isLt)
      rw [layerSame_decides base _ _ _ totalA totalB (relAt_admits children fields id children.length) _
        (relAt_decides base children fields id children.length) (fields.at sort)
        (fields_at_total fields total sort) (same sort) (admit sort) (decide sort)]
      case px => exact layerOver_total _ totalA fields total sort
      case py =>
        simp only [Core.Pure, Phrase.admitted, sumOf_parts_total _ totalB _ (fields_at_total fields total sort),
          totalB, Bool.and_self]
      simp only [phrase_eval, Var.get]
      rw [fields_layerRel_closeLayer base (ResultChild children fields) (Ty.data children fields)
        (RelAt base children fields id children.length) fields sort _ (Probability.Tree.unroll t') kids induction]
      cases t' with
      | node ctor' field' kids' =>
          simp only [pos, true_and, Probability.Tree.unroll]
          constructor <;> intro h <;> cases h <;> rfl
end Tree

section Close
variable (base : Base)

theorem dataSame_decides (children : Children) (fields : Fields children) (total : fields.total = true)
    (same : (s : Nat) → FieldsSame (fields.at s)) (admit : ∀ s, FieldsAdmit (fields.at s) (same s))
    (decide : ∀ s, FieldsDecide base (fields.at s) (same s)) (sort : Nat) :
    Decides base (dataSame children fields same sort) Eq := by
  intro Δ x y px py p env
  refine (relAt_decides base children fields id children.length sort (Δ := Δ) _ y
    (dataFold_pure children fields total same admit sort x px) py p env).trans ?_
  simp only [phrase_eval]
  exact data_tree base children fields total same admit decide env _
    (assemble_algebraAt base _ env fields _ _ (fun s => dataPer_pure children fields total same admit s)
      (dataAlgebra_pure children fields total same admit)) _ _
theorem algebraAt_single (child : Nat → Ty) {ctors : List (List Nat)} (list : FieldList ctors)
    (result : Nat → Ty)
    (algebra : (Fields.algebraOver child (Fields.cons list Fields.nil (rest := [])) result).denote base) x :
    Fields.algebraAt base child (Fields.cons list Fields.nil (rest := [])) result algebra 0 x = algebra x := rfl

theorem closeLayer_list_cons (child : Nat → Ty) (element : Ty) (head : element.denote base)
    (kids : (index : Fin ((Children.signature Ty.list.children).arity 0 ⟨1, by decide⟩)) →
      (child ((Children.signature Ty.list.children).childSort 0 ⟨1, by decide⟩ index)).denote base) :
    Fields.closeLayer base child (Ty.list.fields element) 0 ⟨⟨1, by decide⟩, head, kids⟩ =
      Sum.inr (head, kids ⟨0, by decide⟩) := rfl

theorem list_all (element : Ty) (g : (Ty.list element).denote base → Bool) (P : element.denote base → Prop)
    (nil : g (encodeList base element []) = true)
    (cons : ∀ head tail, g (encodeList base element (head :: tail)) = true ↔
      P head ∧ g (encodeList base element tail) = true) :
    ∀ list, g (encodeList base element list) = true ↔ ∀ entry ∈ list, P entry
  | [] => by simp [nil]
  | head :: tail => by rw [cons, list_all element g P nil cons tail]; simp

theorem tensorSame_decides (shape : Shape) {element : Ty} (total : element.total = true)
    {same : Same element element} (admits : Admits same) (decides : Decides base same Eq) :
    Decides base (tensorSame shape same) Eq := by
  intro Δ x y px py p env
  have reduce := bind2_eval base x y (tensorBody shape same) p px py (tensorBody_pure shape total admits) env
  refine (iff_of_eq (congrArg (· = true) reduce)).trans ?_
  simp only [tensorBody, phrase_eval]
  refine (list_all base (.index shape)
    (fun t : (Ty.list (.index shape)).denote base =>
      Probability.Tree.fold (Result := fun sort => ([Ty.bool].getD sort .unit).denote base) _ t)
    (fun i => x.eval base px env i = y.eval base py env i) ?_ ?_ (Shape.enumerate shape)).trans ?_
  case refine_3 =>
    exact ⟨fun h => funext fun i => h i (Shape.mem_enumerate shape i), fun h i _ => h ▸ rfl⟩
  case refine_1 => rfl
  case refine_2 =>
    intro head tail
    simp only [encodeList, Probability.Tree.fold]
    rw [algebraAt_single, closeLayer_list_cons]
    simp only [Ty.share, Var.get]
    have entry : ∀ {Γ : Ctx} (tensor : Val Γ (.tensor shape element)) (index : Val Γ (.index shape)),
        Core.Pure tensor → Core.Pure index → Core.Pure (Phrase.tensorIndex tensor index) :=
      fun _ _ pt pi => Bool.and_eq_true_iff.mpr ⟨pt, pi⟩
    split <;> rename_i hc
    · have hd := (decides _ _ (entry _ _ (by exact total) (by rfl)) (entry _ _ (by exact total) (by rfl)) _ _).mp hc
      simp only [phrase_eval, Var.get] at hd
      exact ⟨fun r => ⟨hd, r⟩, fun ⟨_, r⟩ => r⟩
    · refine ⟨fun e => absurd e (by simp [LiteralForm.denote]), fun ⟨e, _⟩ => ?_⟩
      refine absurd (hc.symm.trans ((decides _ _ (entry _ _ (by exact total) (by rfl)) (entry _ _ (by exact total) (by rfl)) _ _).mpr ?_))
        Bool.false_ne_true
      simp only [phrase_eval, Var.get]
      exact e
end Close

section Keys
variable (base : Base)

theorem decides_congr {A B : Ty} {s : Same A B} {R R' : A.denote base → B.denote base → Prop}
    (decides : Decides base s R) (iff : ∀ a b, R a b ↔ R' a b) : Decides base s R' :=
  fun x y px py p env => (decides x y px py p env).trans (iff _ _)

theorem sumRel_eq {A B : Ty} : ∀ (a b : (Ty.sum A B).denote base), SumRel base Eq Eq a b ↔ a = b
  | .inl _, .inl _ => ⟨fun h => h ▸ rfl, Sum.inl.inj⟩
  | .inr _, .inr _ => ⟨fun h => h ▸ rfl, Sum.inr.inj⟩
  | .inl _, .inr _ => by simp [SumRel]
  | .inr _, .inl _ => by simp [SumRel]

mutual

theorem same_decides : {key : Ty} → (keyType : Key key) → Decides base (same keyType) Eq
  | _, .unit => fun x y _ _ _ _ => by
      show (Phrase.bool true).eval base _ _ = true ↔ _
      simp only [phrase_eval]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _, .bool => fun x y px py p env => by
      show (Phrase.ite x y (.ite y (.bool false) (.bool true))).eval base p env = true ↔ _
      simp only [phrase_eval]
      cases x.eval base px env <;> cases y.eval base py env <;> simp [LiteralForm.denote]
  | _, .nat => fun x y px py p env => by
      show (Phrase.natEq x y).eval base p env = true ↔ _
      simp only [phrase_eval]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩
  | _, .index _ => fun x y px py p env => by
      show (Phrase.indexEq x y).eval base p env = true ↔ _
      simp only [phrase_eval]
      exact Shape.indexEqual_iff
  | _, .product leftKey rightKey => fun x y px py p env => by
      have fx := fst_pure leftKey.total rightKey.total px
      have fy := fst_pure leftKey.total rightKey.total py
      have sx := snd_pure leftKey.total rightKey.total px
      have sy := snd_pure leftKey.total rightKey.total py
      have pl := same_admits leftKey _ _ fx fy
      have pr := same_admits rightKey _ _ sx sy
      refine (ite_false_eval base _ _ p pl pr env).trans ?_
      refine (and_congr (same_decides leftKey _ _ fx fy pl env)
        (same_decides rightKey _ _ sx sy pr env)).trans ?_
      simp only [phrase_eval]
      exact Prod.ext_iff.symm
  | _, .sum leftKey rightKey =>
      decides_congr base
        (sumSame_decides base leftKey.total leftKey.total rightKey.total rightKey.total
          (same_admits leftKey) (same_admits rightKey) (same_decides leftKey) (same_decides rightKey))
        (sumRel_eq base)
  | _, .tensor shape element =>
      tensorSame_decides base shape element.total (same_admits element) (same_decides element)
  | _, .data (children := children) (fields := fields) sort keys =>
      dataSame_decides base children fields keys.total (fieldsSame keys) (fieldsSame_admit keys)
        (fieldsSame_decide keys) sort

theorem fieldsSame_decide : {children : Children} → {fields : Fields children} →
    (keys : KeyFields fields) → (s : Nat) → FieldsDecide base (fields.at s) (fieldsSame keys s)
  | _, _, .nil, _ => trivial
  | _, _, .cons head _, 0 => fieldListSame_decide head
  | _, _, .cons _ tail, s + 1 => fieldsSame_decide tail s

theorem fieldListSame_decide : {ctors : List (List Nat)} → {list : FieldList ctors} →
    (keys : KeyFieldList list) → FieldsDecide base list (fieldListSame keys)
  | _, _, .nil => trivial
  | _, _, .cons key rest => ⟨same_decides key, fieldListSame_decide rest⟩

end

end Keys

theorem body_pure {key : Ty} (keyType : Key key) {context : Ctx} :
    Core.Pure ((same keyType (Δ := [key, key]) bound1 bound0).rename (operands (context := context))) :=
  (Phrase.admitted_rename _ _).trans (same_admits keyType bound1 bound0 keyType.total keyType.total)

end RePPL.Ch.Syntax.KeyCompare
