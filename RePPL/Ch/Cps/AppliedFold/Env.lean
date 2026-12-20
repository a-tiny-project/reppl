module

public import RePPL.Ch.Cps.AppliedFold.FixBridge
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section Env

variable {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}

/-- Compile-time representation of a source value in terms of target values,
tracking child subtrees and multi-constructor unrolled layers symbolically so
no per-node heap closures are allocated. -/
inductive Binding (ctors : List (List Nat)) (list : FieldList ctors) (R : Ty) (target : Ctx) :
    Ty → Type where
  | plain {ty : Ty} (val : Val target ty) : Binding ctors list R target ty
  | child (tree : Val target (.data [ctors] (.cons list .nil) 0)) : Binding ctors list R target R
  | pair {left right : Ty}
      (first : Binding ctors list R target left) (second : Binding ctors list R target right) :
      Binding ctors list R target (.product left right)
  | layer {kids nextKids : List Nat} {restCtors : List (List Nat)}
      (field : Ty) (nextField : Ty) (rest : FieldList restCtors)
      (hz : ctorsAllZero (kids :: nextKids :: restCtors) = true)
      (val : Val target (.sum
        (Ty.part (.data [ctors] (.cons list .nil)) kids field)
        (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts (.data [ctors] (.cons list .nil)))))) :
      Binding ctors list R target (.sum
        (Ty.part (fun sort => [R].getD sort .unit) kids field)
        (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts (fun sort => [R].getD sort .unit))))

/-- Weaken a binding into an extended target context. -/
@[expose] def Binding.weaken {target : Ctx} (extra : Ty) :
    {ty : Ty} → Binding ctors list R target ty → Binding ctors list R (extra :: target) ty
  | _, .plain val => .plain (val.weaken extra)
  | _, .child tree => .child (tree.weaken extra)
  | _, .pair first second => .pair (first.weaken extra) (second.weaken extra)
  | _, .layer field nextField rest hz val => .layer field nextField rest hz (val.weaken extra)

/-- Extract an ordinary runtime value from a binding when it contains no
symbolic children or layers. -/
@[expose] def Binding.toPlain? {target : Ctx} : {ty : Ty} → Binding ctors list R target ty → Option (Val target ty)
  | _, .plain val => some val
  | _, .pair first second =>
      match first.toPlain?, second.toPlain? with
      | some f, some s => some (.pair f s)
      | _, _ => none
  | _, .child _ => none
  | _, .layer _ _ _ _ _ => none

/-- Safety of every runtime value leaf carried by a binding. -/
@[reducible, expose] def BindingSafe {target : Ctx} : {ty : Ty} → Binding ctors list R target ty → Prop
  | _, .plain val => Safe val Measure.Set.univ
  | _, .child tree => Safe tree Measure.Set.univ
  | _, .pair first second => BindingSafe first ∧ BindingSafe second
  | _, .layer _ _ _ _ val => Safe val Measure.Set.univ

theorem BindingSafe.weaken {target : Ctx} (extra : Ty) :
    {ty : Ty} → {b : Binding ctors list R target ty} →
      BindingSafe b → BindingSafe (b.weaken extra)
  | _, .plain _, h => Safe.rename _ _ h
  | _, .child _, h => Safe.rename _ _ h
  | _, .pair _ _, h => ⟨BindingSafe.weaken extra h.1, BindingSafe.weaken extra h.2⟩
  | _, .layer _ _ _ _ _, h => Safe.rename _ _ h

theorem Binding.toPlain?_safe {target : Ctx} :
    {ty : Ty} → {b : Binding ctors list R target ty} → BindingSafe b →
      {val : Val target ty} → b.toPlain? = some val → Safe val Measure.Set.univ
  | _, .plain _, h, _, found => by simp only [Binding.toPlain?] at found; cases found; exact h
  | _, .pair f s, h, _, found => by
      simp only [Binding.toPlain?] at found
      cases h1 : f.toPlain? with
      | none => rw [h1] at found; cases found
      | some fv =>
          rw [h1] at found
          cases h2 : s.toPlain? with
          | none => rw [h2] at found; cases found
          | some sv =>
              rw [h2] at found
              cases found
              exact Safe.pair (Binding.toPlain?_safe h.1 h1) (Binding.toPlain?_safe h.2 h2)
  | _, .child _, _, _, found => by simp only [Binding.toPlain?] at found; cases found
  | _, .layer _ _ _ _ _, _, _, found => by simp only [Binding.toPlain?] at found; cases found

/-- Semantic relation connecting a compile-time binding in `target` to a source
carrier value, ensuring every symbolic child subtree has strictly smaller
`Probability.Tree.rank` than `curTree` and folds under `foldFn` to the source
value. -/
@[reducible, expose] def BindingRel {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier) :
    {ty : Ty} → (b : Binding ctors list R target ty) → BindingSafe b →
      (Space.Types.space ty).Carrier → Prop
  | _, .plain val, valSafe, sourceVal =>
      Safe.Meaning.meaning val valSafe targetEnv = sourceVal
  | _, .child tree, treeSafe, sourceVal =>
      Probability.Tree.rank (Safe.Meaning.meaning tree treeSafe targetEnv) <
          Probability.Tree.rank curTree ∧
        foldFn (Safe.Meaning.meaning tree treeSafe targetEnv) = sourceVal
  | _, .pair first second, pairSafe, sourceVal =>
      BindingRel foldFn curTree targetEnv first pairSafe.1 sourceVal.1 ∧
        BindingRel foldFn curTree targetEnv second pairSafe.2 sourceVal.2
  | _, .layer (kids := kids) (nextKids := nextKids) (restCtors := restCtors) field nextField rest hz val,
      valSafe, sourceVal =>
      let list' : FieldList (kids :: nextKids :: restCtors) :=
        .cons (children := kids) field (.cons (children := nextKids) nextField rest)
      let opened := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list').apply
        (Safe.Meaning.meaning val valSafe targetEnv)
      (∀ index : Fin ((kids :: nextKids :: restCtors).get opened.1).length,
        Probability.Tree.rank
          (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
            (kidsAllZero_get ((kids :: nextKids :: restCtors).get opened.1) (ctorsAllZero_get hz opened.1) index)
            (opened.2.2 index)) <
          Probability.Tree.rank curTree) ∧
      sourceVal = (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list').apply
        ⟨opened.1, opened.2.1, fun index =>
          let hZero := kidsAllZero_get ((kids :: nextKids :: restCtors).get opened.1)
            (ctorsAllZero_get hz opened.1) index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (opened.2.2 index)))⟩

theorem BindingRel.weaken {target : Ctx} (extra : Ty)
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (extraVal : (Space.Types.space extra).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier) :
    {ty : Ty} → {b : Binding ctors list R target ty} → {bSafe : BindingSafe b} →
      {sourceVal : (Space.Types.space ty).Carrier} →
      BindingRel foldFn curTree targetEnv b bSafe sourceVal →
      BindingRel (target := extra :: target) foldFn curTree (extraVal, targetEnv)
        (b.weaken extra) (BindingSafe.weaken extra bSafe) sourceVal
  | _, .plain val, valSafe, _, rel => by
      change Safe.Meaning.meaning (val.weaken extra) (Safe.rename _ _ valSafe) (extraVal, targetEnv) = _
      rw [Safe.Meaning.weaken val valSafe (Safe.rename _ _ valSafe) extraVal targetEnv]
      exact rel
  | _, .child tree, treeSafe, _, rel => by
      change Probability.Tree.rank (Safe.Meaning.meaning (tree.weaken extra) (Safe.rename _ _ treeSafe)
          (extraVal, targetEnv)) < _ ∧ _
      rw [Safe.Meaning.weaken tree treeSafe (Safe.rename _ _ treeSafe) extraVal targetEnv]
      exact rel
  | _, .pair _ _, _, _, rel =>
      ⟨BindingRel.weaken extra foldFn curTree extraVal targetEnv rel.1,
        BindingRel.weaken extra foldFn curTree extraVal targetEnv rel.2⟩
  | _, .layer (kids := kids) (nextKids := nextKids) (restCtors := restCtors) field nextField rest hz val,
      valSafe, sourceVal, rel => by
      let list' : FieldList (kids :: nextKids :: restCtors) :=
        .cons (children := kids) field (.cons (children := nextKids) nextField rest)
      let P : (Space.Types.space (Ty.sumOf (list'.parts (.data [ctors] (.cons list .nil))))).Carrier → Prop :=
        fun v =>
          let opened := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list').apply v
          (∀ index : Fin ((kids :: nextKids :: restCtors).get opened.1).length,
            Probability.Tree.rank
              (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
                (kidsAllZero_get ((kids :: nextKids :: restCtors).get opened.1) (ctorsAllZero_get hz opened.1) index)
                (opened.2.2 index)) <
              Probability.Tree.rank curTree) ∧
          sourceVal = (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list').apply
            ⟨opened.1, opened.2.1, fun index =>
              let hZero := kidsAllZero_get ((kids :: nextKids :: restCtors).get opened.1)
                (ctorsAllZero_get hz opened.1) index
              ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
                (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
                  hZero (opened.2.2 index)))⟩
      have hEq : Safe.Meaning.meaning (val.weaken extra) (Safe.rename _ _ valSafe) (extraVal, targetEnv) =
          Safe.Meaning.meaning val valSafe targetEnv :=
        Safe.Meaning.weaken val valSafe (Safe.rename _ _ valSafe) extraVal targetEnv
      change P (Safe.Meaning.meaning (val.weaken extra) (Safe.rename _ _ valSafe) (extraVal, targetEnv))
      exact hEq.symm ▸ (rel : P (Safe.Meaning.meaning val valSafe targetEnv))

theorem Binding.toPlain?_rel {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier) :
    {ty : Ty} → {b : Binding ctors list R target ty} → {bSafe : BindingSafe b} →
      {val : Val target ty} → (found : b.toPlain? = some val) →
      {sourceVal : (Space.Types.space ty).Carrier} →
      BindingRel foldFn curTree targetEnv b bSafe sourceVal →
      Safe.Meaning.meaning val (Binding.toPlain?_safe bSafe found) targetEnv = sourceVal
  | _, .plain _, _, _, found, _, rel => by
      simp only [Binding.toPlain?] at found; cases found; exact rel
  | _, .pair f s, h, _, found, _, rel => by
      simp only [Binding.toPlain?] at found
      cases h1 : f.toPlain? with
      | none => rw [h1] at found; cases found
      | some fv =>
          rw [h1] at found
          cases h2 : s.toPlain? with
          | none => rw [h2] at found; cases found
          | some sv =>
              rw [h2] at found
              cases found
              rw [Safe.Rules.pair_apply _ _ _ (Binding.toPlain?_safe h.1 h1) (Binding.toPlain?_safe h.2 h2)]
              exact Prod.ext (Binding.toPlain?_rel foldFn curTree targetEnv h1 rel.1)
                (Binding.toPlain?_rel foldFn curTree targetEnv h2 rel.2)
  | _, .child _, _, _, found, _, _ => by simp only [Binding.toPlain?] at found; cases found
  | _, .layer _ _ _ _ _, _, _, found, _, _ => by simp only [Binding.toPlain?] at found; cases found

/-- Deconstruct a right-nested product of child subtrees into nested `.child`
bindings. -/
@[expose] def deconstructChildren {target : Ctx} :
    (head : Nat) → (rest : List Nat) → kidsAllZero (head :: rest) = true →
      Val target (Ty.children (.data [ctors] (.cons list .nil)) head rest) →
      Binding ctors list R target (Ty.children (fun sort => [R].getD sort .unit) head rest)
  | 0, [], _, val => .child val
  | 0, next :: rest, hz, val =>
      .pair (.child (.projectFirst val)) (deconstructChildren next rest hz (.projectSecond val))
  | _ + 1, _, hz, _ => by simp [kidsAllZero] at hz

theorem deconstructChildren_safe {target : Ctx} :
    (head : Nat) → (rest : List Nat) → (hz : kidsAllZero (head :: rest) = true) →
      (val : Val target (Ty.children (.data [ctors] (.cons list .nil)) head rest)) →
      Safe val Measure.Set.univ → BindingSafe (deconstructChildren (R := R) head rest hz val)
  | 0, [], _, _, valSafe => valSafe
  | 0, next :: rest, hz, val, valSafe =>
      ⟨Safe.projectFirst valSafe,
        deconstructChildren_safe next rest hz (.projectSecond val) (Safe.projectSecond valSafe)⟩
  | _ + 1, _, hz, _, _ => by simp [kidsAllZero] at hz

theorem deconstructChildren_rel {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier) :
    (head : Nat) → (rest : List Nat) → (hz : kidsAllZero (head :: rest) = true) →
      (val : Val target (Ty.children (.data [ctors] (.cons list .nil)) head rest)) →
      (valSafe : Safe val Measure.Set.univ) →
      (subs : (index : Fin (head :: rest).length) →
        (Space.Data.Ty.childSpaces (.data [ctors] (.cons list .nil)) (head :: rest) index).Carrier) →
      Safe.Meaning.meaning val valSafe targetEnv =
        Space.Data.Ty.childrenOfHom (.data [ctors] (.cons list .nil)) head rest subs →
      (∀ index : Fin (head :: rest).length,
        Probability.Tree.rank
          (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
            (kidsAllZero_get (head :: rest) hz index) (subs index)) <
          Probability.Tree.rank curTree) →
      BindingRel foldFn curTree targetEnv
        (deconstructChildren (R := R) head rest hz val)
        (deconstructChildren_safe head rest hz val valSafe)
        (Space.Data.Ty.childrenOfHom (fun sort => [R].getD sort .unit) head rest fun index =>
          let hZero := kidsAllZero_get (head :: rest) hz index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (subs index))))
  | 0, [], hz, val, valSafe, subs, eqVal, hRank => by
      refine ⟨?_, ?_⟩
      · rw [eqVal]
        exact hRank ⟨0, Nat.succ_pos _⟩
      · rw [eqVal]
        rfl
  | 0, next :: rest, hz, val, valSafe, subs, eqVal, hRank => by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Safe.Rules.projectFirst_apply _ (Safe.projectFirst valSafe) valSafe, eqVal]
        exact hRank ⟨0, Nat.succ_pos _⟩
      · rw [Safe.Rules.projectFirst_apply _ (Safe.projectFirst valSafe) valSafe, eqVal]
        rfl
      · have sndEq : Safe.Meaning.meaning (.projectSecond val) (Safe.projectSecond valSafe) targetEnv =
            Space.Data.Ty.childrenOfHom (.data [ctors] (.cons list .nil)) next rest
              (fun index => subs ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩) := by
          rw [Safe.Rules.projectSecond_apply _ (Safe.projectSecond valSafe) valSafe, eqVal]
          rfl
        exact deconstructChildren_rel foldFn curTree targetEnv next rest hz
          (.projectSecond val) (Safe.projectSecond valSafe)
          (fun index => subs ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩) sndEq
          (fun index => hRank ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩)
  | _ + 1, _, hz, _, _, _, _, _ => by simp [kidsAllZero] at hz

/-- Deconstruct a constructor part (its field plus any child subtrees) into a
compile-time binding. -/
@[expose] def deconstructPart {target : Ctx} :
    (kids : List Nat) → (field : Ty) → kidsAllZero kids = true →
      Val target (Ty.part (.data [ctors] (.cons list .nil)) kids field) →
      Binding ctors list R target (Ty.part (fun sort => [R].getD sort .unit) kids field)
  | [], _, _, val => .plain val
  | head :: rest, _, hz, val =>
      .pair (.plain (.projectFirst val)) (deconstructChildren head rest hz (.projectSecond val))

theorem deconstructPart_safe {target : Ctx} :
    (kids : List Nat) → (field : Ty) → (hz : kidsAllZero kids = true) →
      (val : Val target (Ty.part (.data [ctors] (.cons list .nil)) kids field)) →
      Safe val Measure.Set.univ → BindingSafe (deconstructPart (R := R) kids field hz val)
  | [], _, _, _, valSafe => valSafe
  | head :: rest, _, hz, val, valSafe =>
      ⟨Safe.projectFirst valSafe,
        deconstructChildren_safe head rest hz (.projectSecond val) (Safe.projectSecond valSafe)⟩

theorem deconstructPart_rel {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier)
    (kids : List Nat) (field : Ty) (hz : kidsAllZero kids = true)
    (val : Val target (Ty.part (.data [ctors] (.cons list .nil)) kids field))
    (valSafe : Safe val Measure.Set.univ)
    (fieldVal : (Space.Types.space field).Carrier)
    (subs : (index : Fin kids.length) →
      (Space.Data.Ty.childSpaces (.data [ctors] (.cons list .nil)) kids index).Carrier)
    (eqVal : Safe.Meaning.meaning val valSafe targetEnv =
      Space.Data.Ty.closePartHom (.data [ctors] (.cons list .nil)) kids field (fieldVal, subs))
    (hRank : ∀ index : Fin kids.length,
      Probability.Tree.rank
        (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
          (kidsAllZero_get kids hz index) (subs index)) <
        Probability.Tree.rank curTree) :
    BindingRel foldFn curTree targetEnv
      (deconstructPart (R := R) kids field hz val)
      (deconstructPart_safe kids field hz val valSafe)
      (Space.Data.Ty.closePartHom (fun sort => [R].getD sort .unit) kids field
        (fieldVal, fun index =>
          let hZero := kidsAllZero_get kids hz index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (subs index))))) := by
  cases kids with
  | nil => exact eqVal
  | cons head rest =>
      dsimp only [deconstructPart, deconstructPart_safe, BindingRel]
      refine ⟨?_, ?_⟩
      · rw [Safe.Rules.projectFirst_apply _ (Safe.projectFirst valSafe) valSafe, eqVal]
        rfl
      · have sndEq : Safe.Meaning.meaning (.projectSecond val) (Safe.projectSecond valSafe) targetEnv =
            Space.Data.Ty.childrenOfHom (.data [ctors] (.cons list .nil)) head rest subs := by
          rw [Safe.Rules.projectSecond_apply _ (Safe.projectSecond valSafe) valSafe, eqVal]
          rfl
        exact deconstructChildren_rel foldFn curTree targetEnv head rest hz
          (.projectSecond val) (Safe.projectSecond valSafe) subs sndEq hRank

/-- Deconstruct a layer: an empty layer is plain, a single-constructor layer is
immediately unpacked into its part binding, and a multi-constructor layer stays
a `.layer` sum binding. -/
@[expose] def deconstructLayer {target : Ctx} :
    {ctors' : List (List Nat)} → (list' : FieldList ctors') → ctorsAllZero ctors' = true →
      Val target (Ty.sumOf (list'.parts (.data [ctors] (.cons list .nil)))) →
      Binding ctors list R target (Ty.sumOf (list'.parts (fun sort => [R].getD sort .unit)))
  | _, .nil, _, val => .plain val
  | kids :: _, .cons field .nil, hz, val =>
      deconstructPart kids field (Bool.and_eq_true_iff.mp hz).1 val
  | _ :: _ :: _, .cons field (.cons next rest), hz, val =>
      .layer field next rest hz val

theorem deconstructLayer_safe {target : Ctx} :
    {ctors' : List (List Nat)} → (list' : FieldList ctors') → (hz : ctorsAllZero ctors' = true) →
      (val : Val target (Ty.sumOf (list'.parts (.data [ctors] (.cons list .nil))))) →
      Safe val Measure.Set.univ → BindingSafe (deconstructLayer (R := R) list' hz val)
  | _, .nil, _, _, valSafe => valSafe
  | kids :: _, .cons field .nil, hz, val, valSafe =>
      deconstructPart_safe kids field (Bool.and_eq_true_iff.mp hz).1 val valSafe
  | _ :: _ :: _, .cons _ (.cons _ _), _, _, valSafe => valSafe

theorem deconstructLayer_rel {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier)
    {ctors' : List (List Nat)} (list' : FieldList ctors') (hz : ctorsAllZero ctors' = true)
    (val : Val target (Ty.sumOf (list'.parts (.data [ctors] (.cons list .nil)))))
    (valSafe : Safe val Measure.Set.univ)
    (sourceVal : (Space.Types.space (Ty.sumOf (list'.parts (fun sort => [R].getD sort .unit)))).Carrier)
    (hLayer :
      let opened := Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list'
        (Safe.Meaning.meaning val valSafe targetEnv)
      (∀ index : Fin (ctors'.get opened.1).length,
        Probability.Tree.rank
          (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
            (kidsAllZero_get (ctors'.get opened.1) (ctorsAllZero_get hz opened.1) index)
            (opened.2.2 index)) <
          Probability.Tree.rank curTree) ∧
      sourceVal = Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list'
        ⟨opened.1, opened.2.1, fun index =>
          let hZero := kidsAllZero_get (ctors'.get opened.1) (ctorsAllZero_get hz opened.1) index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (opened.2.2 index)))⟩) :
    BindingRel foldFn curTree targetEnv
      (deconstructLayer (R := R) list' hz val)
      (deconstructLayer_safe list' hz val valSafe) sourceVal := by
  cases list' with
  | nil => exact (Safe.Meaning.meaning val valSafe targetEnv).1.elim0
  | cons field tail =>
      cases tail with
      | nil =>
          obtain ⟨hRank, hSource⟩ := hLayer
          rename_i kids
          have closeEq : Safe.Meaning.meaning val valSafe targetEnv =
              Space.Data.Ty.closePartHom (.data [ctors] (.cons list .nil)) kids field
                (Space.Data.Ty.openPartHom (.data [ctors] (.cons list .nil)) kids field
                  (Safe.Meaning.meaning val valSafe targetEnv)) :=
            (Space.Data.Ty.closePart_openPart (.data [ctors] (.cons list .nil)) kids field _).symm
          rw [hSource]
          exact deconstructPart_rel foldFn curTree targetEnv kids field
            (Bool.and_eq_true_iff.mp hz).1 val valSafe _ _ closeEq hRank
      | cons next rest => exact hLayer

/-- Environment mapping each source variable to a compile-time binding in
`target`. -/
structure Env (ctors : List (List Nat)) (list : FieldList ctors) (R : Ty) (source target : Ctx) where
  get : ∀ {ty : Ty}, Var source ty → Binding ctors list R target ty

@[expose] def Env.weaken {source target : Ctx} (extra : Ty) (env : Env ctors list R source target) :
    Env ctors list R source (extra :: target) :=
  ⟨fun boundVar => (env.get boundVar).weaken extra⟩

@[expose] def Env.cons {source target : Ctx} {bound : Ty} (binding : Binding ctors list R target bound)
    (env : Env ctors list R source target) : Env ctors list R (bound :: source) target :=
  ⟨fun {_} boundVar => match boundVar with
    | .head => binding
    | .tail inner => env.get inner⟩

@[expose] def Env.consPlain {source target : Ctx} {bound : Ty} (env : Env ctors list R source target) :
    Env ctors list R (bound :: source) (bound :: target) :=
  Env.cons (.plain (.var .head)) (env.weaken bound)

/-- Extract a plain variable image from a binding when it is `.plain (.var w)`. -/
@[expose] def Binding.asVar? {target : Ctx} : {ty : Ty} → Binding ctors list R target ty → Option (Var target ty)
  | _, .plain (.var w) => some w
  | _, _ => none

/-- Partial renaming extracting the variables mapped directly to target
variables. -/
@[expose] def Env.partialRenaming {source target : Ctx} (env : Env ctors list R source target) :
    PartialRenaming source target :=
  fun boundVar => (env.get boundVar).asVar?

@[expose] def EnvSafe {source target : Ctx} (env : Env ctors list R source target) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), BindingSafe (env.get boundVar)

@[expose] def EnvRel {source target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (env : Env ctors list R source target) (envSafe : EnvSafe env)
    (sourceEnv : (Space.Types.environment source).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty),
    BindingRel foldFn curTree targetEnv (env.get boundVar) (envSafe boundVar)
      (Space.Types.lookup boundVar sourceEnv)

theorem EnvSafe.weaken {source target : Ctx} (extra : Ty) {env : Env ctors list R source target}
    (envSafe : EnvSafe env) : EnvSafe (env.weaken extra) :=
  fun boundVar => BindingSafe.weaken extra (envSafe boundVar)

theorem EnvSafe.cons {source target : Ctx} {bound : Ty}
    {binding : Binding ctors list R target bound} {env : Env ctors list R source target}
    (bSafe : BindingSafe binding) (envSafe : EnvSafe env) : EnvSafe (Env.cons binding env) := by
  intro ty boundVar
  cases boundVar with
  | head => exact bSafe
  | tail inner => exact envSafe inner

theorem EnvSafe.consPlain {source target : Ctx} {bound : Ty}
    {env : Env ctors list R source target} (envSafe : EnvSafe env) :
    EnvSafe (env.consPlain (bound := bound)) :=
  EnvSafe.cons (binding := .plain (.var .head)) (Safe.var .head) (EnvSafe.weaken bound envSafe)

theorem EnvRel.weaken {source target : Ctx} (extra : Ty)
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {env : Env ctors list R source target} {envSafe : EnvSafe env}
    {sourceEnv : (Space.Types.environment source).Carrier}
    {targetEnv : (Space.Types.environment target).Carrier}
    (rel : EnvRel foldFn curTree env envSafe sourceEnv targetEnv)
    (extraVal : (Space.Types.space extra).Carrier) :
    EnvRel foldFn curTree (env.weaken extra) (EnvSafe.weaken extra envSafe) sourceEnv (extraVal, targetEnv) :=
  fun boundVar => BindingRel.weaken extra foldFn curTree extraVal targetEnv (rel boundVar)

theorem EnvRel.cons {source target : Ctx} {bound : Ty}
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {binding : Binding ctors list R target bound} {bSafe : BindingSafe binding}
    {env : Env ctors list R source target} {envSafe : EnvSafe env}
    {boundVal : (Space.Types.space bound).Carrier}
    {sourceEnv : (Space.Types.environment source).Carrier}
    {targetEnv : (Space.Types.environment target).Carrier}
    (bRel : BindingRel foldFn curTree targetEnv binding bSafe boundVal)
    (envRel : EnvRel foldFn curTree env envSafe sourceEnv targetEnv) :
    EnvRel foldFn curTree (Env.cons binding env) (EnvSafe.cons bSafe envSafe) (boundVal, sourceEnv) targetEnv := by
  intro ty boundVar
  cases boundVar with
  | head => exact bRel
  | tail inner => exact envRel inner

theorem EnvRel.consPlain {source target : Ctx} {bound : Ty}
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {env : Env ctors list R source target} {envSafe : EnvSafe env}
    {sourceEnv : (Space.Types.environment source).Carrier}
    {targetEnv : (Space.Types.environment target).Carrier}
    (envRel : EnvRel foldFn curTree env envSafe sourceEnv targetEnv)
    (boundVal : (Space.Types.space bound).Carrier) :
    EnvRel foldFn curTree (env.consPlain (bound := bound)) (EnvSafe.consPlain envSafe)
      (boundVal, sourceEnv) (boundVal, targetEnv) :=
  EnvRel.cons (binding := .plain (.var .head)) (bSafe := Safe.var .head)
    (envSafe := EnvSafe.weaken bound envSafe)
    (Safe.Values.var_apply .head (Safe.var .head) (boundVal, targetEnv))
    (EnvRel.weaken (envSafe := envSafe) bound envRel boundVal)

private theorem binding_var_rel {target : Ctx}
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {targetEnv : (Space.Types.environment target).Carrier}
    {ty : Ty} {b : Binding ctors list R target ty} {bSafe : BindingSafe b}
    {sourceVal : (Space.Types.space ty).Carrier} {image : Var target ty}
    (hRel : BindingRel foldFn curTree targetEnv b bSafe sourceVal)
    (hMatch : b.asVar? = some image) :
    sourceVal = Space.Types.lookup image targetEnv := by
  cases b with
  | plain val =>
      cases val with
      | var w =>
          simp only [Binding.asVar?, Option.some.injEq] at hMatch
          subst hMatch
          dsimp only [BindingRel] at hRel
          rw [Safe.Values.var_apply] at hRel
          exact hRel.symm
      | _ => simp only [Binding.asVar?] at hMatch; cases hMatch
  | child _ => simp only [Binding.asVar?] at hMatch; cases hMatch
  | pair _ _ => simp only [Binding.asVar?] at hMatch; cases hMatch
  | layer _ _ _ _ _ => simp only [Binding.asVar?] at hMatch; cases hMatch

theorem EnvRel.partialRenaming_agree {source target : Ctx}
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {env : Env ctors list R source target} {envSafe : EnvSafe env}
    {sourceEnv : (Space.Types.environment source).Carrier}
    {targetEnv : (Space.Types.environment target).Carrier}
    (envRel : EnvRel foldFn curTree env envSafe sourceEnv targetEnv) :
    ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      env.partialRenaming boundVar = some image →
        Space.Types.lookup boundVar sourceEnv = Space.Types.lookup image targetEnv :=
  fun boundVar _ found => binding_var_rel (envRel boundVar) found

@[expose] def asLam? {ctx : Ctx} {a b : Ty} (fn : Val ctx (.arrow a b)) :
    Option { body : Val (a :: ctx) b // sizeOf body < sizeOf fn } :=
  match fn with
  | .lam body => some ⟨body, by simp_wf; omega⟩
  | _ => none

theorem asLam?_eq_some {ctx : Ctx} {a b : Ty}
    {fn : Val ctx (.arrow a b)} {body : Val (a :: ctx) b} {hLt : sizeOf body < sizeOf fn}
    (h : asLam? fn = some ⟨body, hLt⟩) : fn = .lam body := by
  cases fn with
  | lam inner => simp only [asLam?, Option.some.injEq, Subtype.mk.injEq] at h; rw [h]
  | _ => simp only [asLam?] at h; cases h

/-- One-step simplicity check over a value phrase. -/
@[expose] def isSimpleValStep (rec : {ctx : Ctx} → {ty : Ty} → Val ctx ty → Bool) :
    {ctx : Ctx} → {ty : Ty} → Val ctx ty → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .literal _ _ => true
  | _, _, .nullary _ => true
  | _, _, .pair a b => rec a && rec b
  | _, _, .atomEq a b => rec a && rec b
  | _, _, .indexEq a b => rec a && rec b
  | _, _, .indexArith _ a b => rec a && rec b
  | _, _, .binary _ a b => rec a && rec b
  | _, _, .tensorIndex a b => rec a && rec b
  | _, _, .dotGeneral _ _ _ a b => rec a && rec b
  | _, _, .scatterAdd _ a b c => rec a && rec b && rec c
  | _, _, .app a b => rec a && rec b
  | _, _, .projectFirst a => rec a
  | _, _, .projectSecond a => rec a
  | _, _, .inl a => rec a
  | _, _, .inr a => rec a
  | _, _, .unary _ a => rec a
  | _, _, .reduce _ _ a => rec a
  | _, _, .roll a => rec a
  | _, _, .unroll a _ => rec a
  | _, _, .ite c l r => rec c && rec l && rec r
  | _, _, .valueSumCases c l r => rec c && rec l && rec r
  | _, _, .lam _ => false
  | _, _, .tabulate _ => false
  | _, _, .fold _ _ _ => false
  | _, _, .thunk _ => false

@[expose] def isSimpleValAt : Nat → {ctx : Ctx} → {ty : Ty} → Val ctx ty → Bool
  | 0, _, _, _ => false
  | n + 1, _, _, val => isSimpleValStep (isSimpleValAt n) val

/-- Whether a value contains no lambdas, folds, tabulations, or thunks so
small beta-reduction cannot duplicate loops or closures. -/
@[expose] def isSimpleVal {ctx : Ctx} {ty : Ty} (val : Val ctx ty) : Bool :=
  isSimpleValAt val.size val

@[expose] def evalBindingStep
    (rec : {source target : Ctx} → Env ctors list R source target →
      {ty : Ty} → Val source ty → Option (Binding ctors list R target ty))
    {source target : Ctx} (env : Env ctors list R source target)
    {ty : Ty} (val : Val source ty) : Option (Binding ctors list R target ty) :=
  match val with
  | .var boundVar => some (env.get boundVar)
  | .unit => some (.plain .unit)
  | .literal form value => some (.plain (.literal form value))
  | .nullary op => some (.plain (.nullary op))
  | .pair first second =>
      match rec env first, rec env second with
      | some f, some s => some (.pair f s)
      | _, _ => none
  | .projectFirst child =>
      match rec env child with
      | some (.pair f _) => some f
      | some b => b.toPlain?.map fun p => .plain (.projectFirst p)
      | none => none
  | .projectSecond child =>
      match rec env child with
      | some (.pair _ s) => some s
      | some b => b.toPlain?.map fun p => .plain (.projectSecond p)
      | none => none
  | .inl child =>
      ((rec env child).bind Binding.toPlain?).map fun v => .plain (.inl v)
  | .inr child =>
      ((rec env child).bind Binding.toPlain?).map fun v => .plain (.inr v)
  | .atomEq left right =>
      match (rec env left).bind Binding.toPlain?, (rec env right).bind Binding.toPlain? with
      | some l, some r => some (.plain (.atomEq l r))
      | _, _ => none
  | .indexEq left right =>
      match (rec env left).bind Binding.toPlain?, (rec env right).bind Binding.toPlain? with
      | some l, some r => some (.plain (.indexEq l r))
      | _, _ => none
  | .indexArith op left right =>
      match (rec env left).bind Binding.toPlain?, (rec env right).bind Binding.toPlain? with
      | some l, some r => some (.plain (.indexArith op l r))
      | _, _ => none
  | .unary op operand =>
      ((rec env operand).bind Binding.toPlain?).map fun v => .plain (.unary op v)
  | .binary op left right =>
      match (rec env left).bind Binding.toPlain?, (rec env right).bind Binding.toPlain? with
      | some l, some r => some (.plain (.binary op l r))
      | _, _ => none
  | .reduce op numeric tensor =>
      ((rec env tensor).bind Binding.toPlain?).map fun v => .plain (.reduce op numeric v)
  | .tensorIndex tensor index =>
      match (rec env tensor).bind Binding.toPlain?, (rec env index).bind Binding.toPlain? with
      | some t, some i => some (.plain (.tensorIndex t i))
      | _, _ => none
  | .dotGeneral spec numeric valid lhs rhs =>
      match (rec env lhs).bind Binding.toPlain?, (rec env rhs).bind Binding.toPlain? with
      | some l, some r => some (.plain (.dotGeneral spec numeric valid l r))
      | _, _ => none
  | .scatterAdd numeric baseTensor indices updates =>
      match (rec env baseTensor).bind Binding.toPlain?,
          (rec env indices).bind Binding.toPlain?,
          (rec env updates).bind Binding.toPlain? with
      | some bt, some idx, some upd => some (.plain (.scatterAdd numeric bt idx upd))
      | _, _, _ => none
  | .roll child =>
      ((rec env child).bind Binding.toPlain?).map fun v => .plain (.roll v)
  | .unroll child h =>
      ((rec env child).bind Binding.toPlain?).map fun v => .plain (.unroll v h)
  | .fold algebra tree h =>
      match (rec env algebra).bind Binding.toPlain?, (rec env tree).bind Binding.toPlain? with
      | some a, some t => some (.plain (.fold a t h))
      | _, _ => none
  | .ite cond left right =>
      match (rec env cond).bind Binding.toPlain?,
          (rec env left).bind Binding.toPlain?,
          (rec env right).bind Binding.toPlain? with
      | some c, some l, some r => some (.plain (.ite c l r))
      | _, _, _ => none
  | .valueSumCases scrutinee left right =>
      match (rec env scrutinee).bind Binding.toPlain?,
          (rec env.consPlain left).bind Binding.toPlain?,
          (rec env.consPlain right).bind Binding.toPlain? with
      | some s, some l, some r => some (.plain (.valueSumCases s l r))
      | _, _, _ => none
  | .lam body =>
      ((rec env.consPlain body).bind Binding.toPlain?).map fun b => .plain (.lam b)
  | .app fn arg =>
      match asLam? fn with
      | some ⟨body, _⟩ =>
          if isSimpleVal body && body.size ≤ 32 then
            match rec env arg with
            | some b => rec (Env.cons b env) body
            | none => none
          else
            match (rec env fn).bind Binding.toPlain?, (rec env arg).bind Binding.toPlain? with
            | some f, some a => some (.plain (.app f a))
            | _, _ => none
      | none =>
          match (rec env fn).bind Binding.toPlain?, (rec env arg).bind Binding.toPlain? with
          | some f, some a => some (.plain (.app f a))
          | _, _ => none
  | .tabulate body =>
      ((rec env.consPlain body).bind Binding.toPlain?).map fun b => .plain (.tabulate b)
  | .thunk _ => none

@[expose] def evalBindingAt : Nat → {source target : Ctx} → Env ctors list R source target →
    {ty : Ty} → Val source ty → Option (Binding ctors list R target ty)
  | 0, _, _, _, _, _ => none
  | n + 1, _, _, env, _, val => evalBindingStep (evalBindingAt n) env val

/-- Symbolically evaluate a value phrase into a compile-time binding. Pure
values without symbolic children or layers produce `.plain` target values;
pairs and projections propagate `.child` and `.layer` bindings without
allocating closures. -/
@[expose] def evalBinding {source target : Ctx} (env : Env ctors list R source target)
    {ty : Ty} (val : Val source ty) : Option (Binding ctors list R target ty) :=
  evalBindingAt val.size env val

/-- Evaluate a source value to an ordinary target value when it contains no
symbolic children or layers. -/
@[expose] def evalPlainVal {source target : Ctx} (env : Env ctors list R source target)
    {ty : Ty} (val : Val source ty) : Option (Val target ty) :=
  (evalBinding env val).bind Binding.toPlain?

/-- Evaluate a primitive argument tuple to target arguments. -/
@[expose] def evalPlainArgs {source target : Ctx} (env : Env ctors list R source target) :
    {types : List Ty} → Phrase source (.args types) → Option (Phrase target (.args types))
  | [], .argsNil => some .argsNil
  | _ :: _, .argsCons first rest =>
      match evalPlainVal env first, evalPlainArgs env rest with
      | some f, some r => some (.argsCons f r)
      | _, _ => none

private theorem option_bind_toPlain_eq_some {target : Ctx} {ty : Ty}
    {ob : Option (Binding ctors list R target ty)} {v : Val target ty}
    (h : ob.bind Binding.toPlain? = some v) :
    ∃ b, ob = some b ∧ b.toPlain? = some v := by
  cases ob with
  | none => cases h
  | some b => exact ⟨b, rfl, h⟩

private theorem evalBindingStep_sound
    {rec : {source target : Ctx} → Env ctors list R source target →
      {ty : Ty} → Val source ty → Option (Binding ctors list R target ty)}
    (ih : ∀ {source target : Ctx} {env : Env ctors list R source target}
      (envSafe : EnvSafe env) {ty : Ty} (val : Val source ty) {b : Binding ctors list R target ty},
      rec env val = some b →
      ∃ (valSafe : Safe val Measure.Set.univ) (bSafe : BindingSafe b),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space R).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          BindingRel foldFn curTree targetEnv b bSafe (Safe.Meaning.meaning val valSafe sourceEnv))
    {source target : Ctx} {env : Env ctors list R source target}
    (envSafe : EnvSafe env) {ty : Ty} (val : Val source ty) {b : Binding ctors list R target ty}
    (found : evalBindingStep rec env val = some b) :
    ∃ (valSafe : Safe val Measure.Set.univ) (bSafe : BindingSafe b),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space R).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        BindingRel foldFn curTree targetEnv b bSafe (Safe.Meaning.meaning val valSafe sourceEnv) := by
  cases val with
  | var boundVar =>
      cases found
      refine ⟨Safe.var boundVar, envSafe boundVar, fun _ _ _ _ envRel => ?_⟩
      rw [Safe.Values.var_apply]
      exact envRel boundVar
  | unit =>
      cases found
      refine ⟨Safe.unit, Safe.unit, fun _ _ _ _ _ => ?_⟩
      dsimp only [BindingRel]
      rw [Safe.Rules.unit_apply, Safe.Rules.unit_apply]
  | literal form value =>
      cases found
      refine ⟨Safe.literal form value, Safe.literal form value, fun _ _ _ _ _ => ?_⟩
      dsimp only [BindingRel]
      rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]
  | nullary op =>
      cases found
      refine ⟨Safe.nullary op, Safe.nullary op, fun _ _ _ _ _ => ?_⟩
      dsimp only [BindingRel]
      rw [Safe.Rules.nullary_apply, Safe.Rules.nullary_apply]
  | pair first second =>
      simp only [evalBindingStep] at found
      cases hf : rec env first with
      | none => rw [hf] at found; cases found
      | some fb =>
          rw [hf] at found
          cases hs : rec env second with
          | none => rw [hs] at found; cases found
          | some sb =>
              rw [hs] at found
              cases found
              obtain ⟨fSafe, fbSafe, fRel⟩ := ih envSafe first hf
              obtain ⟨sSafe, sbSafe, sRel⟩ := ih envSafe second hs
              refine ⟨Safe.pair fSafe sSafe, ⟨fbSafe, sbSafe⟩, fun foldFn curTree sEnv tEnv eRel => ?_⟩
              rw [Safe.Rules.pair_apply first second _ fSafe sSafe sEnv]
              exact ⟨fRel foldFn curTree sEnv tEnv eRel, sRel foldFn curTree sEnv tEnv eRel⟩
  | projectFirst child =>
      simp only [evalBindingStep] at found
      cases hc : rec env child with
      | none => rw [hc] at found; cases found
      | some cb =>
          rw [hc] at found
          obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe child hc
          cases cb with
          | pair f s =>
              cases found
              refine ⟨Safe.projectFirst cSafe, cbSafe.1, fun foldFn curTree sEnv tEnv eRel => ?_⟩
              rw [Safe.Rules.projectFirst_apply child _ cSafe sEnv]
              exact (cRel foldFn curTree sEnv tEnv eRel).1
          | plain v =>
              simp only [Binding.toPlain?, Option.map_some, Option.some.injEq] at found
              subst found
              refine ⟨Safe.projectFirst cSafe, Safe.projectFirst cbSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.projectFirst_apply _ _ cbSafe tEnv,
                Safe.Rules.projectFirst_apply _ _ cSafe sEnv]
              exact congrArg Prod.fst (cRel foldFn curTree sEnv tEnv eRel)
          | child _ => simp only [Binding.toPlain?, Option.map_none] at found; cases found
  | projectSecond child =>
      simp only [evalBindingStep] at found
      cases hc : rec env child with
      | none => rw [hc] at found; cases found
      | some cb =>
          rw [hc] at found
          obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe child hc
          cases cb with
          | pair f s =>
              cases found
              refine ⟨Safe.projectSecond cSafe, cbSafe.2, fun foldFn curTree sEnv tEnv eRel => ?_⟩
              rw [Safe.Rules.projectSecond_apply child _ cSafe sEnv]
              exact (cRel foldFn curTree sEnv tEnv eRel).2
          | plain v =>
              simp only [Binding.toPlain?, Option.map_some, Option.some.injEq] at found
              subst found
              refine ⟨Safe.projectSecond cSafe, Safe.projectSecond cbSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.projectSecond_apply _ _ cbSafe tEnv,
                Safe.Rules.projectSecond_apply _ _ cSafe sEnv]
              exact congrArg Prod.snd (cRel foldFn curTree sEnv tEnv eRel)
          | child _ => simp only [Binding.toPlain?, Option.map_none] at found; cases found
  | inl child =>
      simp only [evalBindingStep] at found
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨cb, hc, hp⟩ := option_bind_toPlain_eq_some hv
      obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe child hc
      have vSafe := Binding.toPlain?_safe cbSafe hp
      refine ⟨Safe.inl cSafe, Safe.inl vSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      rw [Safe.Rules.inl_apply _ _ vSafe tEnv, Safe.Rules.inl_apply _ _ cSafe sEnv]
      exact congrArg Sum.inl (Binding.toPlain?_rel foldFn curTree tEnv hp (cRel foldFn curTree sEnv tEnv eRel))
  | inr child =>
      simp only [evalBindingStep] at found
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨cb, hc, hp⟩ := option_bind_toPlain_eq_some hv
      obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe child hc
      have vSafe := Binding.toPlain?_safe cbSafe hp
      refine ⟨Safe.inr cSafe, Safe.inr vSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      rw [Safe.Rules.inr_apply _ _ vSafe tEnv, Safe.Rules.inr_apply _ _ cSafe sEnv]
      exact congrArg Sum.inr (Binding.toPlain?_rel foldFn curTree tEnv hp (cRel foldFn curTree sEnv tEnv eRel))
  | atomEq left right =>
      simp only [evalBindingStep] at found
      cases hl : (rec env left).bind Binding.toPlain? with
      | none => rw [hl] at found; cases found
      | some lv =>
          rw [hl] at found
          cases hr : (rec env right).bind Binding.toPlain? with
          | none => rw [hr] at found; cases found
          | some rv =>
              rw [hr] at found; cases found
              obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
              obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
              obtain ⟨lSafe, lbSafe, lRel⟩ := ih envSafe left hlb
              obtain ⟨rSafe, rbSafe, rRel⟩ := ih envSafe right hrb
              have lvSafe := Binding.toPlain?_safe lbSafe hlp
              have rvSafe := Binding.toPlain?_safe rbSafe hrp
              refine ⟨Safe.atomEq lSafe rSafe, Safe.atomEq lvSafe rvSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.atomEq_apply _ _ _ lvSafe rvSafe tEnv,
                Safe.Rules.atomEq_apply _ _ _ lSafe rSafe sEnv,
                Binding.toPlain?_rel foldFn curTree tEnv hlp (lRel foldFn curTree sEnv tEnv eRel),
                Binding.toPlain?_rel foldFn curTree tEnv hrp (rRel foldFn curTree sEnv tEnv eRel)]
  | indexEq left right =>
      simp only [evalBindingStep] at found
      cases hl : (rec env left).bind Binding.toPlain? with
      | none => rw [hl] at found; cases found
      | some lv =>
          rw [hl] at found
          cases hr : (rec env right).bind Binding.toPlain? with
          | none => rw [hr] at found; cases found
          | some rv =>
              rw [hr] at found; cases found
              obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
              obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
              obtain ⟨lSafe, lbSafe, lRel⟩ := ih envSafe left hlb
              obtain ⟨rSafe, rbSafe, rRel⟩ := ih envSafe right hrb
              have lvSafe := Binding.toPlain?_safe lbSafe hlp
              have rvSafe := Binding.toPlain?_safe rbSafe hrp
              refine ⟨Safe.indexEq lSafe rSafe, Safe.indexEq lvSafe rvSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.indexEq_apply _ _ _ lvSafe rvSafe tEnv,
                Safe.Rules.indexEq_apply _ _ _ lSafe rSafe sEnv,
                Binding.toPlain?_rel foldFn curTree tEnv hlp (lRel foldFn curTree sEnv tEnv eRel),
                Binding.toPlain?_rel foldFn curTree tEnv hrp (rRel foldFn curTree sEnv tEnv eRel)]
  | indexArith op left right =>
      simp only [evalBindingStep] at found
      cases hl : (rec env left).bind Binding.toPlain? with
      | none => rw [hl] at found; cases found
      | some lv =>
          rw [hl] at found
          cases hr : (rec env right).bind Binding.toPlain? with
          | none => rw [hr] at found; cases found
          | some rv =>
              rw [hr] at found; cases found
              obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
              obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
              obtain ⟨lSafe, lbSafe, lRel⟩ := ih envSafe left hlb
              obtain ⟨rSafe, rbSafe, rRel⟩ := ih envSafe right hrb
              have lvSafe := Binding.toPlain?_safe lbSafe hlp
              have rvSafe := Binding.toPlain?_safe rbSafe hrp
              refine ⟨Safe.indexArith op lSafe rSafe, Safe.indexArith op lvSafe rvSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.indexArith_apply op _ _ _ lvSafe rvSafe tEnv,
                Safe.Rules.indexArith_apply op _ _ _ lSafe rSafe sEnv,
                Binding.toPlain?_rel foldFn curTree tEnv hlp (lRel foldFn curTree sEnv tEnv eRel),
                Binding.toPlain?_rel foldFn curTree tEnv hrp (rRel foldFn curTree sEnv tEnv eRel)]
  | unary op operand =>
      simp only [evalBindingStep] at found
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨cb, hc, hp⟩ := option_bind_toPlain_eq_some hv
      obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe operand hc
      have vSafe := Binding.toPlain?_safe cbSafe hp
      refine ⟨Safe.unary op cSafe, Safe.unary op vSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      rw [Safe.Values.unary_apply op _ _ vSafe tEnv, Safe.Values.unary_apply op _ _ cSafe sEnv,
        Binding.toPlain?_rel foldFn curTree tEnv hp (cRel foldFn curTree sEnv tEnv eRel)]
  | binary op left right =>
      simp only [evalBindingStep] at found
      cases hl : (rec env left).bind Binding.toPlain? with
      | none => rw [hl] at found; cases found
      | some lv =>
          rw [hl] at found
          cases hr : (rec env right).bind Binding.toPlain? with
          | none => rw [hr] at found; cases found
          | some rv =>
              rw [hr] at found; cases found
              obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
              obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
              obtain ⟨lSafe, lbSafe, lRel⟩ := ih envSafe left hlb
              obtain ⟨rSafe, rbSafe, rRel⟩ := ih envSafe right hrb
              have lvSafe := Binding.toPlain?_safe lbSafe hlp
              have rvSafe := Binding.toPlain?_safe rbSafe hrp
              refine ⟨Safe.binary op lSafe rSafe, Safe.binary op lvSafe rvSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Values.binary_apply op _ _ _ lvSafe rvSafe tEnv,
                Safe.Values.binary_apply op _ _ _ lSafe rSafe sEnv,
                Binding.toPlain?_rel foldFn curTree tEnv hlp (lRel foldFn curTree sEnv tEnv eRel),
                Binding.toPlain?_rel foldFn curTree tEnv hrp (rRel foldFn curTree sEnv tEnv eRel)]
  | reduce op numeric tensor =>
      simp only [evalBindingStep] at found
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨cb, hc, hp⟩ := option_bind_toPlain_eq_some hv
      obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe tensor hc
      have vSafe := Binding.toPlain?_safe cbSafe hp
      refine ⟨Safe.reduce op numeric cSafe, Safe.reduce op numeric vSafe,
        fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      rw [Safe.Values.reduce_apply op numeric _ _ vSafe tEnv,
        Safe.Values.reduce_apply op numeric _ _ cSafe sEnv,
        Binding.toPlain?_rel foldFn curTree tEnv hp (cRel foldFn curTree sEnv tEnv eRel)]
  | tensorIndex tensor index =>
      simp only [evalBindingStep] at found
      cases hl : (rec env tensor).bind Binding.toPlain? with
      | none => rw [hl] at found; cases found
      | some lv =>
          rw [hl] at found
          cases hr : (rec env index).bind Binding.toPlain? with
          | none => rw [hr] at found; cases found
          | some rv =>
              rw [hr] at found; cases found
              obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
              obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
              obtain ⟨lSafe, lbSafe, lRel⟩ := ih envSafe tensor hlb
              obtain ⟨rSafe, rbSafe, rRel⟩ := ih envSafe index hrb
              have lvSafe := Binding.toPlain?_safe lbSafe hlp
              have rvSafe := Binding.toPlain?_safe rbSafe hrp
              refine ⟨Safe.tensorIndex lSafe rSafe, Safe.tensorIndex lvSafe rvSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.tensorIndex_apply _ _ _ lvSafe rvSafe tEnv,
                Safe.Rules.tensorIndex_apply _ _ _ lSafe rSafe sEnv,
                Binding.toPlain?_rel foldFn curTree tEnv hlp (lRel foldFn curTree sEnv tEnv eRel),
                Binding.toPlain?_rel foldFn curTree tEnv hrp (rRel foldFn curTree sEnv tEnv eRel)]
  | dotGeneral spec numeric valid lhs rhs =>
      simp only [evalBindingStep] at found
      cases hl : (rec env lhs).bind Binding.toPlain? with
      | none => rw [hl] at found; cases found
      | some lv =>
          rw [hl] at found
          cases hr : (rec env rhs).bind Binding.toPlain? with
          | none => rw [hr] at found; cases found
          | some rv =>
              rw [hr] at found; cases found
              obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
              obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
              obtain ⟨lSafe, lbSafe, lRel⟩ := ih envSafe lhs hlb
              obtain ⟨rSafe, rbSafe, rRel⟩ := ih envSafe rhs hrb
              have lvSafe := Binding.toPlain?_safe lbSafe hlp
              have rvSafe := Binding.toPlain?_safe rbSafe hrp
              refine ⟨Safe.dotGeneral spec numeric valid lSafe rSafe,
                Safe.dotGeneral spec numeric valid lvSafe rvSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.dotGeneral_apply spec numeric valid _ _ _ lvSafe rvSafe tEnv,
                Safe.Rules.dotGeneral_apply spec numeric valid _ _ _ lSafe rSafe sEnv,
                Binding.toPlain?_rel foldFn curTree tEnv hlp (lRel foldFn curTree sEnv tEnv eRel),
                Binding.toPlain?_rel foldFn curTree tEnv hrp (rRel foldFn curTree sEnv tEnv eRel)]
  | scatterAdd numeric baseTensor indices updates =>
      simp only [evalBindingStep] at found
      cases hb : (rec env baseTensor).bind Binding.toPlain? with
      | none => rw [hb] at found; cases found
      | some bv =>
          rw [hb] at found
          cases hi : (rec env indices).bind Binding.toPlain? with
          | none => rw [hi] at found; cases found
          | some iv =>
              rw [hi] at found
              cases hu : (rec env updates).bind Binding.toPlain? with
              | none => rw [hu] at found; cases found
              | some uv =>
                  rw [hu] at found; cases found
                  obtain ⟨bb, hbb, hbp⟩ := option_bind_toPlain_eq_some hb
                  obtain ⟨ib, hib, hip⟩ := option_bind_toPlain_eq_some hi
                  obtain ⟨ub, hub, hup⟩ := option_bind_toPlain_eq_some hu
                  obtain ⟨bSafe, bbSafe, bRel⟩ := ih envSafe baseTensor hbb
                  obtain ⟨iSafe, ibSafe, iRel⟩ := ih envSafe indices hib
                  obtain ⟨uSafe, ubSafe, uRel⟩ := ih envSafe updates hub
                  have bvSafe := Binding.toPlain?_safe bbSafe hbp
                  have ivSafe := Binding.toPlain?_safe ibSafe hip
                  have uvSafe := Binding.toPlain?_safe ubSafe hup
                  refine ⟨Safe.scatterAdd numeric bSafe iSafe uSafe,
                    Safe.scatterAdd numeric bvSafe ivSafe uvSafe,
                    fun foldFn curTree sEnv tEnv eRel => ?_⟩
                  dsimp only [BindingRel]
                  rw [Safe.Rules.scatterAdd_apply numeric _ _ _ _ bvSafe ivSafe uvSafe tEnv,
                    Safe.Rules.scatterAdd_apply numeric _ _ _ _ bSafe iSafe uSafe sEnv,
                    Binding.toPlain?_rel foldFn curTree tEnv hbp (bRel foldFn curTree sEnv tEnv eRel),
                    Binding.toPlain?_rel foldFn curTree tEnv hip (iRel foldFn curTree sEnv tEnv eRel),
                    Binding.toPlain?_rel foldFn curTree tEnv hup (uRel foldFn curTree sEnv tEnv eRel)]
  | roll child =>
      simp only [evalBindingStep] at found
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨cb, hc, hp⟩ := option_bind_toPlain_eq_some hv
      obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe child hc
      have vSafe := Binding.toPlain?_safe cbSafe hp
      refine ⟨Safe.roll cSafe, Safe.roll vSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      refine (Safe.Meaning.meaning_apply _ (Safe.roll vSafe) tEnv).trans ?_
      refine (Safe.rollOn_apply v (Safe.roll vSafe) vSafe (Region.everywhere target tEnv)).trans ?_
      refine Eq.trans ?_ ((Safe.Meaning.meaning_apply _ (Safe.roll cSafe) sEnv).trans
        (Safe.rollOn_apply child (Safe.roll cSafe) cSafe (Region.everywhere source sEnv))).symm
      exact congrArg _ ((Safe.Meaning.meaning_apply v vSafe tEnv).symm.trans
        ((Binding.toPlain?_rel foldFn curTree tEnv hp (cRel foldFn curTree sEnv tEnv eRel)).trans
          (Safe.Meaning.meaning_apply child cSafe sEnv)))
  | unroll child eq =>
      obtain ⟨rfl⟩ := eq
      simp only [evalBindingStep] at found
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨cb, hc, hp⟩ := option_bind_toPlain_eq_some hv
      obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe child hc
      have vSafe := Binding.toPlain?_safe cbSafe hp
      refine ⟨Safe.unroll cSafe, Safe.unroll vSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      refine (Safe.Meaning.meaning_apply _ (Safe.unroll vSafe) tEnv).trans ?_
      refine (Safe.unrollOn_apply v (Safe.unroll vSafe) vSafe (Region.everywhere target tEnv)).trans ?_
      refine Eq.trans ?_ ((Safe.Meaning.meaning_apply _ (Safe.unroll cSafe) sEnv).trans
        (Safe.unrollOn_apply child (Safe.unroll cSafe) cSafe (Region.everywhere source sEnv))).symm
      exact congrArg _ ((Safe.Meaning.meaning_apply v vSafe tEnv).symm.trans
        ((Binding.toPlain?_rel foldFn curTree tEnv hp (cRel foldFn curTree sEnv tEnv eRel)).trans
          (Safe.Meaning.meaning_apply child cSafe sEnv)))
  | fold algebra tree eq =>
      obtain ⟨rfl⟩ := eq
      simp only [evalBindingStep] at found
      cases ha : (rec env algebra).bind Binding.toPlain? with
      | none => rw [ha] at found; cases found
      | some av =>
          rw [ha] at found
          cases ht : (rec env tree).bind Binding.toPlain? with
          | none => rw [ht] at found; cases found
          | some tv =>
              rw [ht] at found; cases found
              obtain ⟨ab, hab, hap⟩ := option_bind_toPlain_eq_some ha
              obtain ⟨tb, htb, htp⟩ := option_bind_toPlain_eq_some ht
              obtain ⟨aSafe, abSafe, aRel⟩ := ih envSafe algebra hab
              obtain ⟨tSafe, tbSafe, tRel⟩ := ih envSafe tree htb
              have avSafe := Binding.toPlain?_safe abSafe hap
              have tvSafe := Binding.toPlain?_safe tbSafe htp
              refine ⟨Safe.fold aSafe tSafe, Safe.fold avSafe tvSafe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              dsimp only [BindingRel]
              rw [Safe.Rules.fold_apply _ _ _ avSafe tvSafe tEnv,
                Safe.Rules.fold_apply _ _ _ aSafe tSafe sEnv,
                Binding.toPlain?_rel foldFn curTree tEnv hap (aRel foldFn curTree sEnv tEnv eRel),
                Binding.toPlain?_rel foldFn curTree tEnv htp (tRel foldFn curTree sEnv tEnv eRel)]
  | ite cond left right =>
      simp only [evalBindingStep] at found
      cases hc : (rec env cond).bind Binding.toPlain? with
      | none => rw [hc] at found; cases found
      | some cv =>
          rw [hc] at found
          cases hl : (rec env left).bind Binding.toPlain? with
          | none => rw [hl] at found; cases found
          | some lv =>
              rw [hl] at found
              cases hr : (rec env right).bind Binding.toPlain? with
              | none => rw [hr] at found; cases found
              | some rv =>
                  rw [hr] at found; cases found
                  obtain ⟨cb, hcb, hcp⟩ := option_bind_toPlain_eq_some hc
                  obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
                  obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
                  obtain ⟨cSafe, cbSafe, cRel⟩ := ih envSafe cond hcb
                  obtain ⟨lSafe, lbSafe, lRel⟩ := ih envSafe left hlb
                  obtain ⟨rSafe, rbSafe, rRel⟩ := ih envSafe right hrb
                  have cvSafe := Binding.toPlain?_safe cbSafe hcp
                  have lvSafe := Binding.toPlain?_safe lbSafe hlp
                  have rvSafe := Binding.toPlain?_safe rbSafe hrp
                  refine ⟨Safe.ite cSafe lSafe rSafe, Safe.ite cvSafe lvSafe rvSafe,
                    fun foldFn curTree sEnv tEnv eRel => ?_⟩
                  dsimp only [BindingRel]
                  rw [Safe.Values.ite_apply _ _ _ _ cvSafe lvSafe rvSafe tEnv,
                    Safe.Values.ite_apply _ _ _ _ cSafe lSafe rSafe sEnv,
                    Binding.toPlain?_rel foldFn curTree tEnv hcp (cRel foldFn curTree sEnv tEnv eRel),
                    Binding.toPlain?_rel foldFn curTree tEnv hlp (lRel foldFn curTree sEnv tEnv eRel),
                    Binding.toPlain?_rel foldFn curTree tEnv hrp (rRel foldFn curTree sEnv tEnv eRel)]
  | @valueSumCases _ leftTy rightTy _ scrutinee left right =>
      simp only [evalBindingStep] at found
      cases hs : (rec env scrutinee).bind Binding.toPlain? with
      | none => rw [hs] at found; cases found
      | some sv =>
          rw [hs] at found
          cases hl : (rec env.consPlain left).bind Binding.toPlain? with
          | none => rw [hl] at found; cases found
          | some lv =>
              rw [hl] at found
              cases hr : (rec env.consPlain right).bind Binding.toPlain? with
              | none => rw [hr] at found; cases found
              | some rv =>
                  rw [hr] at found; cases found
                  obtain ⟨sb, hsb, hsp⟩ := option_bind_toPlain_eq_some hs
                  obtain ⟨lb, hlb, hlp⟩ := option_bind_toPlain_eq_some hl
                  obtain ⟨rb, hrb, hrp⟩ := option_bind_toPlain_eq_some hr
                  obtain ⟨sSafe, sbSafe, sRel⟩ := ih envSafe scrutinee hsb
                  obtain ⟨lSafe, lbSafe, lRel⟩ := ih (EnvSafe.consPlain envSafe) left hlb
                  obtain ⟨rSafe, rbSafe, rRel⟩ := ih (EnvSafe.consPlain envSafe) right hrb
                  have svSafe := Binding.toPlain?_safe sbSafe hsp
                  have lvSafe := Binding.toPlain?_safe lbSafe hlp
                  have rvSafe := Binding.toPlain?_safe rbSafe hrp
                  refine ⟨Safe.valueSumCases sSafe lSafe rSafe,
                    Safe.valueSumCases svSafe lvSafe rvSafe,
                    fun foldFn curTree sEnv tEnv eRel => ?_⟩
                  dsimp only [BindingRel]
                  rw [Safe.Values.valueSumCases_apply _ _ _ _ svSafe lvSafe rvSafe tEnv,
                    Safe.Values.valueSumCases_apply _ _ _ _ sSafe lSafe rSafe sEnv,
                    Space.Operations.sumCases_apply, Space.Operations.sumCases_apply,
                    Binding.toPlain?_rel foldFn curTree tEnv hsp (sRel foldFn curTree sEnv tEnv eRel)]
                  cases Safe.Meaning.meaning scrutinee sSafe sEnv with
                  | inl x =>
                      exact Binding.toPlain?_rel (target := leftTy :: target) foldFn curTree (x, tEnv) hlp
                        (lRel foldFn curTree (x, sEnv) (x, tEnv) (EnvRel.consPlain (envSafe := envSafe) eRel x))
                  | inr y =>
                      exact Binding.toPlain?_rel (target := rightTy :: target) foldFn curTree (y, tEnv) hrp
                        (rRel foldFn curTree (y, sEnv) (y, tEnv) (EnvRel.consPlain (envSafe := envSafe) eRel y))
  | @lam _ argument _ body =>
      simp only [evalBindingStep] at found
      obtain ⟨bv, hbv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨bb, hbb, hbp⟩ := option_bind_toPlain_eq_some hbv
      obtain ⟨bSafe, bbSafe, bRel⟩ := ih (EnvSafe.consPlain envSafe) body hbb
      have bvSafe := Binding.toPlain?_safe bbSafe hbp
      refine ⟨Safe.lam bSafe, Safe.lam bvSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      apply Hom.ext
      intro argVal
      rw [Safe.Values.lam_apply _ _ bvSafe tEnv argVal, Safe.Values.lam_apply _ _ bSafe sEnv argVal]
      exact Binding.toPlain?_rel (target := argument :: target) foldFn curTree (argVal, tEnv) hbp
        (bRel foldFn curTree (argVal, sEnv) (argVal, tEnv) (EnvRel.consPlain (envSafe := envSafe) eRel argVal))
  | app fn arg =>
      simp only [evalBindingStep] at found
      have plainApp :
          (match (rec env fn).bind Binding.toPlain?, (rec env arg).bind Binding.toPlain? with
          | some f, some a => some (.plain (.app f a))
          | _, _ => none) = some b →
          ∃ (valSafe : Safe (.app fn arg) Measure.Set.univ) (bSafe : BindingSafe b),
            ∀ foldFn curTree sEnv tEnv,
              EnvRel foldFn curTree env envSafe sEnv tEnv →
              BindingRel foldFn curTree tEnv b bSafe (Safe.Meaning.meaning (.app fn arg) valSafe sEnv) := by
        intro hApp
        cases hf : (rec env fn).bind Binding.toPlain? with
        | none => rw [hf] at hApp; cases hApp
        | some fv =>
            rw [hf] at hApp
            cases ha : (rec env arg).bind Binding.toPlain? with
            | none => rw [ha] at hApp; cases hApp
            | some av =>
                rw [ha] at hApp; cases hApp
                obtain ⟨fb, hfb, hfp⟩ := option_bind_toPlain_eq_some hf
                obtain ⟨ab, hab, hap⟩ := option_bind_toPlain_eq_some ha
                obtain ⟨fSafe, fbSafe, fRel⟩ := ih envSafe fn hfb
                obtain ⟨aSafe, abSafe, aRel⟩ := ih envSafe arg hab
                have fvSafe := Binding.toPlain?_safe fbSafe hfp
                have avSafe := Binding.toPlain?_safe abSafe hap
                refine ⟨Safe.app fSafe aSafe, Safe.app fvSafe avSafe,
                  fun foldFn curTree sEnv tEnv eRel => ?_⟩
                dsimp only [BindingRel]
                rw [Safe.Values.app_apply _ _ _ fvSafe avSafe tEnv,
                  Safe.Values.app_apply _ _ _ fSafe aSafe sEnv,
                  Binding.toPlain?_rel foldFn curTree tEnv hfp (fRel foldFn curTree sEnv tEnv eRel),
                  Binding.toPlain?_rel foldFn curTree tEnv hap (aRel foldFn curTree sEnv tEnv eRel)]
      cases hLam : asLam? fn with
      | some p =>
          rw [hLam] at found
          rcases p with ⟨body, _⟩
          obtain rfl := asLam?_eq_some hLam
          dsimp only at found
          by_cases hSimple : (isSimpleVal body && decide (body.size ≤ 32)) = true
          · rw [ite_eq_left hSimple] at found
            cases hArg : rec env arg with
            | none => rw [hArg] at found; cases found
            | some b' =>
                rw [hArg] at found
                obtain ⟨aSafe, bSafe, bRel⟩ := ih envSafe arg hArg
                obtain ⟨bodySafe, outSafe, bodyRel⟩ :=
                  ih (EnvSafe.cons bSafe envSafe) body found
                refine ⟨Safe.app (Safe.lam bodySafe) aSafe, outSafe,
                  fun foldFn curTree sEnv tEnv eRel => ?_⟩
                rw [Safe.Values.app_apply _ _ _ (Safe.lam bodySafe) aSafe sEnv,
                  Safe.Values.lam_apply _ _ bodySafe sEnv]
                exact bodyRel foldFn curTree _ tEnv
                  (EnvRel.cons (bSafe := bSafe) (envSafe := envSafe) (bRel foldFn curTree sEnv tEnv eRel) eRel)
          · rw [ite_eq_right hSimple] at found
            exact plainApp found
      | none =>
          rw [hLam] at found; dsimp only at found
          exact plainApp found
  | @tabulate _ shape _ body =>
      simp only [evalBindingStep] at found
      obtain ⟨bv, hbv, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨bb, hbb, hbp⟩ := option_bind_toPlain_eq_some hbv
      obtain ⟨bSafe, bbSafe, bRel⟩ := ih (EnvSafe.consPlain envSafe) body hbb
      have bvSafe := Binding.toPlain?_safe bbSafe hbp
      refine ⟨Safe.tabulate bSafe, Safe.tabulate bvSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
      dsimp only [BindingRel]
      apply Hom.ext
      intro idx
      rw [Safe.Values.tabulate_apply _ _ bvSafe tEnv idx, Safe.Values.tabulate_apply _ _ bSafe sEnv idx]
      exact Binding.toPlain?_rel (target := .index shape :: target) foldFn curTree (idx, tEnv) hbp
        (bRel foldFn curTree (idx, sEnv) (idx, tEnv)
          (EnvRel.consPlain (bound := .index shape) (envSafe := envSafe) eRel idx))
  | thunk _ => cases found

private theorem evalBindingAt_sound (n : Nat) :
    ∀ {source target : Ctx} {env : Env ctors list R source target}
      (envSafe : EnvSafe env) {ty : Ty} (val : Val source ty) {b : Binding ctors list R target ty},
      evalBindingAt n env val = some b →
      ∃ (valSafe : Safe val Measure.Set.univ) (bSafe : BindingSafe b),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space R).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          BindingRel foldFn curTree targetEnv b bSafe (Safe.Meaning.meaning val valSafe sourceEnv) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ found; cases found
  | succ n ih =>
      intro _ _ _ envSafe _ val _ found
      exact evalBindingStep_sound ih envSafe val found

theorem evalBinding_sound {source target : Ctx} {env : Env ctors list R source target}
    (envSafe : EnvSafe env) {ty : Ty} (val : Val source ty) {b : Binding ctors list R target ty}
    (found : evalBinding env val = some b) :
    ∃ (valSafe : Safe val Measure.Set.univ) (bSafe : BindingSafe b),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space R).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        BindingRel foldFn curTree targetEnv b bSafe (Safe.Meaning.meaning val valSafe sourceEnv) :=
  evalBindingAt_sound val.size envSafe val found

theorem evalPlainVal_sound {source target : Ctx} {env : Env ctors list R source target}
    (envSafe : EnvSafe env) {ty : Ty} (val : Val source ty) {val' : Val target ty}
    (found : evalPlainVal env val = some val') :
    ∃ (valSafe : Safe val Measure.Set.univ) (val'Safe : Safe val' Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space R).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        Safe.Meaning.meaning val' val'Safe targetEnv = Safe.Meaning.meaning val valSafe sourceEnv := by
  obtain ⟨b, hb, hp⟩ := option_bind_toPlain_eq_some found
  obtain ⟨valSafe, bSafe, bRel⟩ := evalBinding_sound envSafe val hb
  exact ⟨valSafe, Binding.toPlain?_safe bSafe hp, fun foldFn curTree sEnv tEnv eRel =>
    Binding.toPlain?_rel foldFn curTree tEnv hp (bRel foldFn curTree sEnv tEnv eRel)⟩

theorem evalPlainArgs_sound {source target : Ctx} {env : Env ctors list R source target}
    (envSafe : EnvSafe env) :
    {types : List Ty} → (args : Phrase source (.args types)) → {args' : Phrase target (.args types)} →
      evalPlainArgs env args = some args' →
      ∃ (argsSafe : Safe args Measure.Set.univ) (args'Safe : Safe args' Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space R).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          Safe.Meaning.meaning args' args'Safe targetEnv = Safe.Meaning.meaning args argsSafe sourceEnv
  | [], .argsNil, _, found => by
      simp only [evalPlainArgs] at found; cases found
      exact ⟨Safe.argsNil, Safe.argsNil, fun _ _ _ _ _ => rfl⟩
  | _ :: _, .argsCons first rest, _, found => by
      simp only [evalPlainArgs] at found
      cases hf : evalPlainVal env first with
      | none => rw [hf] at found; cases found
      | some f =>
          rw [hf] at found
          cases hr : evalPlainArgs env rest with
          | none => rw [hr] at found; cases found
          | some r =>
              rw [hr] at found
              cases found
              obtain ⟨fSafe, f'Safe, fEq⟩ := evalPlainVal_sound envSafe first hf
              obtain ⟨rSafe, r'Safe, rEq⟩ := evalPlainArgs_sound envSafe rest hr
              refine ⟨Safe.argsCons fSafe rSafe, Safe.argsCons f'Safe r'Safe,
                fun foldFn curTree sEnv tEnv eRel => ?_⟩
              rw [Safe.Rules.argsCons_apply _ _ _ f'Safe r'Safe tEnv,
                Safe.Rules.argsCons_apply _ _ _ fSafe rSafe sEnv,
                fEq foldFn curTree sEnv tEnv eRel, rEq foldFn curTree sEnv tEnv eRel]

end Env

end RePPL.Ch.Cps.AppliedFold
