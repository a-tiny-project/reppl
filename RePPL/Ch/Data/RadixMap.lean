module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Declared.ConstructorName
import RePPL.Ch.Syntax.Declared.Command
meta import RePPL.Ch.Syntax.Declared.Command
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Meaning.Declared.Combinators
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Syntax.Type.Glyph
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Persistent Binary Radix Finite Maps

`RadixMap τ` is a declared Church tree storing optional values at finite bit-paths
`List 𝔹`. Every lookup and update unrolls only the nodes along the queried bit-path
and folds only the bit-path and its ancestor stack, using zero branching tree folds
and zero closure-typed fold accumulators. Untouched subtrees remain shared in the
declared-data arena across updates and across resampled particle lanes.
-/

namespace RePPL.Ch.Data

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Rules
open RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

/-- A binary radix trie over bit-paths, carrying an optional value at each prefix
and left (`false`) and right (`true`) subtries. -/
ch data RadixMap (τ : Ty) where
  | empty : RadixMap τ
  | branch : (Unit ⊕ τ) → RadixMap τ → RadixMap τ → RadixMap τ

namespace RadixMap

section Syntax

variable {context : Ctx} {τ : Ty}

/-- The root layer of `RadixMap τ`. -/
abbrev Layer (τ : Ty) : Ty :=
  ty% Option {here : Option τ, left : RadixMap τ, right : RadixMap τ}

/-- One ancestor frame along a descended bit-path: the bit taken, the parent's own
optional value, and the untouched sibling subtrie. -/
abbrev Frame (τ : Ty) : Ty :=
  ty% {wentRight : 𝔹, here : Option τ, sibling : RadixMap τ}

abbrev Cursor (τ : Ty) : Ty := ty% {tree : RadixMap τ, frames : List (Frame τ)}

/-- The empty radix map. -/
def emptyVal : Val context (RadixMap τ) := ch% RadixMap.empty

/-- A branch node with an optional value at its prefix and two child subtries. -/
def branchVal (here : Val context (.sum .unit τ))
    (left right : Val context (RadixMap τ)) : Val context (RadixMap τ) :=
  ch% RadixMap.branch here left right

/-- Unroll the root layer of a radix map. -/
def viewVal (tree : Val context (RadixMap τ)) : Val context (Layer τ) := ch% unroll tree

/-- Whether a radix map is the `empty` constructor. -/
def isEmptyVal (tree : Val context (RadixMap τ)) : Val context .bool :=
  ch% match viewVal tree with
  | none => true
  | some _ => false

/-- The optional value stored at the root of a radix map. -/
def hereVal (tree : Val context (RadixMap τ)) : Val context (.sum .unit τ) :=
  ch% match viewVal tree with
  | none => none
  | some node => node.here

/-- The left (`false`) child subtrie, or `emptyVal` on an empty map. -/
def leftVal (tree : Val context (RadixMap τ)) : Val context (RadixMap τ) :=
  ch% match viewVal tree with
  | none => emptyVal
  | some node => node.left

/-- The right (`true`) child subtrie, or `emptyVal` on an empty map. -/
def rightVal (tree : Val context (RadixMap τ)) : Val context (RadixMap τ) :=
  ch% match viewVal tree with
  | none => emptyVal
  | some node => node.right

/-- Select the child subtrie named by `bit` in one unroll. -/
def childVal (bit : Val context .bool) (tree : Val context (RadixMap τ)) :
    Val context (RadixMap τ) :=
  ch% match viewVal tree with
  | none => emptyVal
  | some node => if bit then node.right else node.left

/-- Canonical branch smart constructor collapsing `(inl (), empty, empty)` to `empty`. -/
def mkBranchVal (here : Val context (.sum .unit τ))
    (left right : Val context (RadixMap τ)) : Val context (RadixMap τ) :=
  ch%
    (fun (item : Option τ) => fun (l : RadixMap τ) => fun (r : RadixMap τ) =>
      match item with
      | none =>
        if isEmptyVal l then
          if isEmptyVal r then emptyVal else branchVal none l r
        else branchVal none l r
      | some v => branchVal (some v) l r) here left right

/-- Navigate to the subtrie addressed by `bits` (root bit at the tail of `bits`). -/
def subtreeVal (tree : Val context (RadixMap τ)) (bits : Val context (.list .bool)) :
    Val context (RadixMap τ) := ch% foldr (fun bit sub => childVal bit sub) tree bits

/-- Look up the optional value at `bits`. -/
def lookup? (tree : Val context (RadixMap τ)) (bits : Val context (.list .bool)) :
    Val context (.sum .unit τ) :=
  hereVal (subtreeVal tree bits)

abbrev valueOr (fallback : Val context τ) (entry : Val context (.sum .unit τ)) : Val context τ :=
  ch% match entry with
  | none => fallback
  | some value => value

/-- Look up the value at `bits`, returning `fallback` when absent. -/
def lookupD (fallback : Val context τ) (tree : Val context (RadixMap τ))
    (bits : Val context (.list .bool)) : Val context τ :=
  valueOr fallback (lookup? tree bits)

/-- Descend one bit from `(current, frames)`, unrolling `current` once and pushing
its ancestor frame onto `frames`. -/
def descendStepVal : Val (Cursor τ :: .bool :: context) (Cursor τ) :=
  ch% bit, cursor ⊢ match viewVal cursor.tree with
  | none =>
    { tree := emptyVal
      frames := {wentRight := bit, here := none, sibling := emptyVal} :: cursor.frames }
  | some node =>
    { tree := if bit then node.right else node.left
      frames :=
        { wentRight := bit
          here := node.here
          sibling := if bit then node.left else node.right } :: cursor.frames }

/-- Descend `bits` from `tree`, returning `(leafSubtree, ancestorFrames)`. -/
def descendVal (tree : Val context (RadixMap τ)) (bits : Val context (.list .bool)) :
    Val context (Cursor τ) :=
  ch% foldr (fun bit cursor => descendStepVal) {tree := tree, frames := []} bits

/-- Rebuild one parent node from `frame` and the updated child `sub`. -/
def rebuildFrameVal (frame : Val context (Frame τ)) (sub : Val context (RadixMap τ)) :
    Val context (RadixMap τ) :=
  ch%
    (fun (parent : Frame τ) => fun (child : RadixMap τ) =>
      if parent.wentRight then mkBranchVal parent.here parent.sibling child
      else mkBranchVal parent.here child parent.sibling) frame sub

structure Rebuilder (τ : Ty) where
  apply {ctx : Ctx} : Val ctx (Frame τ) → Val ctx (RadixMap τ) → Val ctx (RadixMap τ)

def Rebuilder.pop (b : Rebuilder τ) :
    Val (Cursor τ :: Frame τ :: context) (Cursor τ) :=
  ch% ignored, cursor ⊢ match listView cursor.frames with
  | none => cursor
  | some stack => {tree := b.apply stack.1 cursor.tree, frames := stack.2}

def Rebuilder.rebuild (b : Rebuilder τ) (leaf : Val context (RadixMap τ))
    (frames : Val context (.list (Frame τ))) : Val context (RadixMap τ) :=
  let result : Val context (Cursor τ) := ch%
    let stack := frames
    foldr (fun frame cursor => b.pop) {tree := leaf, frames := stack} stack
  ch% result.tree

def plain (τ : Ty) : Rebuilder τ := ⟨rebuildFrameVal⟩

def rebuildPopVal : Val (Cursor τ :: Frame τ :: context) (Cursor τ) :=
  (plain τ).pop

def rebuildVal (leaf : Val context (RadixMap τ)) (frames : Val context (.list (Frame τ))) :
    Val context (RadixMap τ) :=
  (plain τ).rebuild leaf frames

/-- Set the optional value at `bits` to `opt`, pruning any resulting empty path. -/
def setOpt (tree : Val context (RadixMap τ)) (bits : Val context (.list .bool))
    (opt : Val context (.sum .unit τ)) : Val context (RadixMap τ) :=
  ch%
    let cursor := descendVal tree bits
    rebuildVal (mkBranchVal opt (leftVal cursor.tree) (rightVal cursor.tree)) cursor.frames

/-- Insert or replace `val` at `bits`. -/
def insert (tree : Val context (RadixMap τ)) (bits : Val context (.list .bool))
    (val : Val context τ) : Val context (RadixMap τ) := ch% setOpt tree bits (some val)

/-- Erase any value at `bits`, collapsing newly empty subtries to `empty`. -/
def erase (tree : Val context (RadixMap τ)) (bits : Val context (.list .bool)) :
    Val context (RadixMap τ) := ch% setOpt tree bits none

/-- Modify a present value at `bits` by `step` (leaving absent keys absent). -/
def modify (tree : Val context (RadixMap τ)) (bits : Val context (.list .bool))
    (step : Val (τ :: context) τ) : Val context (RadixMap τ) :=
  ch%
    let cursor := descendVal tree bits
    rebuildVal
      (mkBranchVal
        (match hereVal cursor.tree with
         | none => none
         | some old => some (step old))
        (leftVal cursor.tree) (rightVal cursor.tree))
      cursor.frames

/-- Read the current value at `bits` (or `fallback` if absent) and store `step` applied
to that value, in a single descent and single rebuild. -/
def getAndUpdate (fallback : Val context τ) (tree : Val context (RadixMap τ))
    (bits : Val context (.list .bool)) (step : Val (τ :: context) τ) :
    Val context (.product τ (RadixMap τ)) :=
  ch%
    let cursor := descendVal tree bits
    let old := valueOr fallback (hereVal cursor.tree)
    (old, rebuildVal
      (mkBranchVal (some (step old)) (leftVal cursor.tree) (rightVal cursor.tree))
      cursor.frames)

end Syntax

/-! ### Purity -/

section Purity

variable {context : Ctx} {τ : Ty}

@[trust_claim] theorem total_eq (τ : Ty) : (RadixMap τ).total = τ.total := by
  change ((true && ((true && τ.total) && true)) && true) = τ.total
  cases τ.total <;> rfl

@[trust_claim] theorem frame_total_eq (τ : Ty) : (Frame τ).total = τ.total := by
  change (true && ((true && τ.total) && (RadixMap τ).total)) = τ.total
  rw [total_eq]
  cases τ.total <;> rfl

private theorem branchPayload_total {τ : Ty} (total : τ.total = true) :
    (Ty.product (.sum .unit τ) (.product (RadixMap τ) (RadixMap τ))).total = true := by
  have rTot := (total_eq τ).trans total
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨rfl, total⟩, Bool.and_eq_true_iff.mpr ⟨rTot, rTot⟩⟩

@[trust_claim] theorem emptyVal_pure (total : τ.total = true) :
    Pure (emptyVal (context := context) (τ := τ)) :=
  Bool.and_eq_true_iff.mpr ⟨(total_eq τ).trans total,
    Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨branchPayload_total total, rfl⟩⟩⟩

@[trust_claim] theorem branchVal_pure {here : Val context (.sum .unit τ)}
    {left right : Val context (RadixMap τ)}
    (hereP : Pure here) (leftP : Pure left) (rightP : Pure right) :
    Pure (branchVal here left right) := by
  have total : τ.total = true :=
    (total_eq τ).symm.trans (left.admitted_total leftP)
  exact Bool.and_eq_true_iff.mpr ⟨(total_eq τ).trans total,
    Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr ⟨branchPayload_total total,
        Bool.and_eq_true_iff.mpr ⟨hereP, Bool.and_eq_true_iff.mpr ⟨leftP, rightP⟩⟩⟩⟩⟩

@[trust_claim] theorem viewVal_pure {tree : Val context (RadixMap τ)} (treeP : Pure tree) :
    Pure (viewVal tree) := by
  have total : τ.total = true :=
    (total_eq τ).symm.trans (tree.admitted_total treeP)
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨rfl, branchPayload_total total⟩, treeP⟩

end Purity

/-! ### Safety everywhere -/

section Safety

variable {context : Ctx} {τ : Ty}

@[trust_claim, safe_rule] theorem emptyVal_safe :
    Safe (emptyVal (context := context) (τ := τ)) Measure.Set.univ :=
  Safe.Constructor.construct_safe 0 0 _ _ Safe.unit

@[trust_claim, safe_rule] theorem branchVal_safe
    {here : Val context (.sum .unit τ)} {left right : Val context (RadixMap τ)}
    (hereS : Safe here Measure.Set.univ)
    (leftS : Safe left Measure.Set.univ) (rightS : Safe right Measure.Set.univ) :
    Safe (branchVal here left right) Measure.Set.univ :=
  Safe.Constructor.construct_safe 0 1 _ _ (Safe.pair hereS (Safe.pair leftS rightS))

@[trust_claim, safe_rule] theorem viewVal_safe {tree : Val context (RadixMap τ)}
    (treeS : Safe tree Measure.Set.univ) :
    Safe (viewVal tree) Measure.Set.univ :=
  Safe.unroll treeS

@[trust_claim, safe_rule] theorem isEmptyVal_safe {tree : Val context (RadixMap τ)}
    (treeS : Safe tree Measure.Set.univ) :
    Safe (isEmptyVal tree) Measure.Set.univ :=
  Safe.valueSumCases (viewVal_safe treeS) (Safe.literal _ _) (Safe.literal _ _)

@[trust_claim, safe_rule] theorem hereVal_safe {tree : Val context (RadixMap τ)}
    (treeS : Safe tree Measure.Set.univ) :
    Safe (hereVal tree) Measure.Set.univ :=
  Safe.valueSumCases (viewVal_safe treeS) (Safe.inl Safe.unit) (Safe.projectFirst (Safe.var _))

@[trust_claim, safe_rule] theorem leftVal_safe {tree : Val context (RadixMap τ)}
    (treeS : Safe tree Measure.Set.univ) :
    Safe (leftVal tree) Measure.Set.univ :=
  Safe.valueSumCases (viewVal_safe treeS) emptyVal_safe
    (Safe.projectFirst (Safe.projectSecond (Safe.var _)))

@[trust_claim, safe_rule] theorem rightVal_safe {tree : Val context (RadixMap τ)}
    (treeS : Safe tree Measure.Set.univ) :
    Safe (rightVal tree) Measure.Set.univ :=
  Safe.valueSumCases (viewVal_safe treeS) emptyVal_safe
    (Safe.projectSecond (Safe.projectSecond (Safe.var _)))

@[trust_claim, safe_rule] theorem childVal_safe {bit : Val context .bool}
    {tree : Val context (RadixMap τ)}
    (bitS : Safe bit Measure.Set.univ) (treeS : Safe tree Measure.Set.univ) :
    Safe (childVal bit tree) Measure.Set.univ :=
  Safe.valueSumCases (viewVal_safe treeS) emptyVal_safe
    (Safe.ite (Safe.rename _ _ bitS)
      (Safe.projectSecond (Safe.projectSecond (Safe.var _)))
      (Safe.projectFirst (Safe.projectSecond (Safe.var _))))

@[trust_claim, safe_rule] theorem mkBranchVal_safe
    {here : Val context (.sum .unit τ)} {left right : Val context (RadixMap τ)}
    (hereS : Safe here Measure.Set.univ)
    (leftS : Safe left Measure.Set.univ) (rightS : Safe right Measure.Set.univ) :
    Safe (mkBranchVal here left right) Measure.Set.univ :=
  Safe.app
    (Safe.app
      (Safe.app
        (Safe.lam (Safe.lam (Safe.lam
          (Safe.valueSumCases (Safe.var _)
            (Safe.ite (isEmptyVal_safe (Safe.var _))
              (Safe.ite (isEmptyVal_safe (Safe.var _))
                emptyVal_safe
                (branchVal_safe (Safe.inl Safe.unit) (Safe.var _) (Safe.var _)))
              (branchVal_safe (Safe.inl Safe.unit) (Safe.var _) (Safe.var _)))
            (branchVal_safe (Safe.inr (Safe.var _)) (Safe.var _) (Safe.var _))))))
        hereS)
      leftS)
    rightS

@[trust_claim, safe_rule] theorem subtreeVal_safe {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ) :
    Safe (subtreeVal tree bits) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (childVal_safe (Safe.var _) (Safe.var _)))) treeS bitsS

@[trust_claim, safe_rule] theorem lookup?_safe {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ) :
    Safe (lookup? tree bits) Measure.Set.univ :=
  hereVal_safe (subtreeVal_safe treeS bitsS)

@[trust_claim, safe_rule] theorem lookupD_safe {fallback : Val context τ}
    {tree : Val context (RadixMap τ)} {bits : Val context (.list .bool)}
    (fallbackS : Safe fallback Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ) :
    Safe (lookupD fallback tree bits) Measure.Set.univ :=
  Safe.valueSumCases (lookup?_safe treeS bitsS) (Safe.rename _ _ fallbackS) (Safe.var _)

@[trust_claim] theorem descendStepVal_safe :
    Safe (descendStepVal (context := context) (τ := τ)) Measure.Set.univ :=
  Safe.valueSumCases (viewVal_safe (Safe.projectFirst (Safe.var _)))
    (Safe.pair emptyVal_safe
      (Safe.listCons (Safe.pair (Safe.var _) (Safe.pair (Safe.inl Safe.unit) emptyVal_safe))
        (Safe.projectSecond (Safe.var _))))
    (Safe.pair
      (Safe.ite (Safe.var _)
        (Safe.projectSecond (Safe.projectSecond (Safe.var _)))
        (Safe.projectFirst (Safe.projectSecond (Safe.var _))))
      (Safe.listCons
        (Safe.pair (Safe.var _)
          (Safe.pair (Safe.projectFirst (Safe.var _))
            (Safe.ite (Safe.var _)
              (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
              (Safe.projectSecond (Safe.projectSecond (Safe.var _))))))
        (Safe.projectSecond (Safe.var _))))

@[trust_claim, safe_rule] theorem descendVal_safe {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ) :
    Safe (descendVal tree bits) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam descendStepVal_safe)) (Safe.pair treeS Safe.listNil) bitsS

@[trust_claim, safe_rule] theorem rebuildFrameVal_safe
    {frame : Val context (Frame τ)} {sub : Val context (RadixMap τ)}
    (frameS : Safe frame Measure.Set.univ) (subS : Safe sub Measure.Set.univ) :
    Safe (rebuildFrameVal frame sub) Measure.Set.univ :=
  Safe.app
    (Safe.app
      (Safe.lam (Safe.lam
        (Safe.ite (Safe.projectFirst (Safe.var _))
          (mkBranchVal_safe (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
            (Safe.projectSecond (Safe.projectSecond (Safe.var _))) (Safe.var _))
          (mkBranchVal_safe (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
            (Safe.var _) (Safe.projectSecond (Safe.projectSecond (Safe.var _)))))))
      frameS)
    subS

def Rebuilder.Valid (b : Rebuilder τ) : Prop :=
  ∀ {ctx : Ctx} {frame : Val ctx (Frame τ)} {sub : Val ctx (RadixMap τ)},
    Safe frame Measure.Set.univ → Safe sub Measure.Set.univ → Safe (b.apply frame sub) Measure.Set.univ

@[trust_claim] theorem plain_valid : (plain τ).Valid :=
  fun hs ht => rebuildFrameVal_safe hs ht

@[trust_claim] theorem Rebuilder.Valid.pop {b : Rebuilder τ} (ok : b.Valid) :
    Safe (b.pop (context := context)) Measure.Set.univ :=
  Safe.valueSumCases (Safe.listView (Safe.projectSecond (Safe.var _)))
    (Safe.var _)
    (Safe.pair
      (ok (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _)))

@[trust_claim] theorem Rebuilder.Valid.rebuild {b : Rebuilder τ} (ok : b.Valid)
    {leaf : Val context (RadixMap τ)} {frames : Val context (.list (Frame τ))}
    (leafS : Safe leaf Measure.Set.univ) (framesS : Safe frames Measure.Set.univ) :
    Safe (b.rebuild leaf frames) Measure.Set.univ :=
  Safe.projectFirst
    (Safe.app
      (Safe.lam
        (Safe.listFold (Safe.lam (Safe.lam ok.pop))
          (Safe.pair (Safe.rename _ _ leafS) (Safe.var _))
          (Safe.var _)))
      framesS)

@[trust_claim] theorem rebuildPopVal_safe :
    Safe (rebuildPopVal (context := context) (τ := τ)) Measure.Set.univ :=
  plain_valid.pop

@[trust_claim, safe_rule] theorem rebuildVal_safe
    {leaf : Val context (RadixMap τ)} {frames : Val context (.list (Frame τ))}
    (leafS : Safe leaf Measure.Set.univ) (framesS : Safe frames Measure.Set.univ) :
    Safe (rebuildVal leaf frames) Measure.Set.univ :=
  plain_valid.rebuild leafS framesS

@[trust_claim, safe_rule] theorem setOpt_safe {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)} {opt : Val context (.sum .unit τ)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (optS : Safe opt Measure.Set.univ) :
    Safe (setOpt tree bits opt) Measure.Set.univ :=
  Safe.app
    (Safe.lam
      (rebuildVal_safe
        (mkBranchVal_safe (Safe.rename _ _ optS)
          (leftVal_safe (Safe.projectFirst (Safe.var _)))
          (rightVal_safe (Safe.projectFirst (Safe.var _))))
        (Safe.projectSecond (Safe.var _))))
    (descendVal_safe treeS bitsS)

@[trust_claim, safe_rule] theorem insert_safe {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)} {val : Val context τ}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (valS : Safe val Measure.Set.univ) :
    Safe (insert tree bits val) Measure.Set.univ :=
  setOpt_safe treeS bitsS (Safe.inr valS)

@[trust_claim, safe_rule] theorem erase_safe {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ) :
    Safe (erase tree bits) Measure.Set.univ :=
  setOpt_safe treeS bitsS (Safe.inl Safe.unit)

@[trust_claim, safe_rule] theorem modify_safe {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)} {step : Val (τ :: context) τ}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (stepS : Safe step Measure.Set.univ) :
    Safe (modify tree bits step) Measure.Set.univ :=
  Safe.app
    (Safe.lam
      (rebuildVal_safe
        (mkBranchVal_safe
          (Safe.valueSumCases (hereVal_safe (Safe.projectFirst (Safe.var _)))
            (Safe.inl Safe.unit)
            (Safe.inr (Safe.rename _ _ stepS)))
          (leftVal_safe (Safe.projectFirst (Safe.var _)))
          (rightVal_safe (Safe.projectFirst (Safe.var _))))
        (Safe.projectSecond (Safe.var _))))
    (descendVal_safe treeS bitsS)

@[trust_claim, safe_rule] theorem getAndUpdate_safe {fallback : Val context τ}
    {tree : Val context (RadixMap τ)} {bits : Val context (.list .bool)}
    {step : Val (τ :: context) τ}
    (fallbackS : Safe fallback Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (stepS : Safe step Measure.Set.univ) :
    Safe (getAndUpdate fallback tree bits step) Measure.Set.univ :=
  Safe.app
    (Safe.lam
      (Safe.app
        (Safe.lam
          (Safe.pair (Safe.var _)
            (rebuildVal_safe
              (mkBranchVal_safe
                (Safe.inr (Safe.rename _ _ stepS))
                (leftVal_safe (Safe.projectFirst (Safe.var _)))
                (rightVal_safe (Safe.projectFirst (Safe.var _))))
              (Safe.projectSecond (Safe.var _)))))
        (Safe.valueSumCases (hereVal_safe (Safe.projectFirst (Safe.var _)))
          (Safe.rename _ _ (Safe.rename _ _ fallbackS))
          (Safe.var _))))
    (descendVal_safe treeS bitsS)

end Safety

/-! ### Carrier model and lookup laws -/

section Laws

variable {τ : Ty}

/-- Carrier point of `emptyVal`. -/
noncomputable def emptyPoint (τ : Ty) : (space (RadixMap τ)).Carrier :=
  Data.roll (RadixMap.fields τ) 0 (Sum.inl () : (space (Layer τ)).Carrier)

/-- Carrier point of `branchVal`. -/
noncomputable def branchPoint {τ : Ty} (here : (space (.sum .unit τ)).Carrier)
    (left right : (space (RadixMap τ)).Carrier) : (space (RadixMap τ)).Carrier :=
  Data.roll (RadixMap.fields τ) 0 (Sum.inr (here, (left, right)) : (space (Layer τ)).Carrier)

/-- Carrier view of a radix map's root layer. -/
noncomputable def viewPoint {τ : Ty} (tree : (space (RadixMap τ)).Carrier) :
    (space (Layer τ)).Carrier :=
  Data.unroll (RadixMap.fields τ) 0 tree

@[trust_claim] theorem viewPoint_empty (τ : Ty) :
    viewPoint (emptyPoint τ) = (Sum.inl () : (space (Layer τ)).Carrier) :=
  congrArg (fun morphism : Hom (space (Layer τ)) (space (Layer τ)) =>
      morphism (Sum.inl () : (space (Layer τ)).Carrier))
    (Data.unroll_roll (RadixMap.fields τ) 0)

@[trust_claim] theorem viewPoint_branch (here : (space (.sum .unit τ)).Carrier)
    (left right : (space (RadixMap τ)).Carrier) :
    viewPoint (branchPoint here left right) =
      (Sum.inr (here, (left, right)) : (space (Layer τ)).Carrier) :=
  congrArg (fun morphism : Hom (space (Layer τ)) (space (Layer τ)) =>
      morphism (Sum.inr (here, (left, right)) : (space (Layer τ)).Carrier))
    (Data.unroll_roll (RadixMap.fields τ) 0)

@[trust_claim] theorem eq_emptyPoint_of_viewPoint {tree : (space (RadixMap τ)).Carrier}
    (h : viewPoint tree = (Sum.inl () : (space (Layer τ)).Carrier)) : tree = emptyPoint τ := by
  have rolled := congrArg (Data.roll (RadixMap.fields τ) 0) h
  have idLaw := congrArg
    (fun morphism : Hom (space (RadixMap τ)) (space (RadixMap τ)) => morphism tree)
    (Data.roll_unroll (RadixMap.fields τ) 0)
  exact idLaw.symm.trans rolled

noncomputable def isEmptyPoint (tree : (space (RadixMap τ)).Carrier) : Bool :=
  match viewPoint tree with
  | .inl () => true
  | .inr _ => false

noncomputable def herePoint (tree : (space (RadixMap τ)).Carrier) :
    (space (.sum .unit τ)).Carrier :=
  match viewPoint tree with
  | .inl () => .inl ()
  | .inr (here, _) => here

noncomputable def leftPoint (tree : (space (RadixMap τ)).Carrier) : (space (RadixMap τ)).Carrier :=
  match viewPoint tree with
  | .inl () => emptyPoint τ
  | .inr (_, left, _) => left

noncomputable def rightPoint (tree : (space (RadixMap τ)).Carrier) : (space (RadixMap τ)).Carrier :=
  match viewPoint tree with
  | .inl () => emptyPoint τ
  | .inr (_, _, right) => right

noncomputable def childPoint (bit : Bool) (tree : (space (RadixMap τ)).Carrier) :
    (space (RadixMap τ)).Carrier :=
  cond bit (rightPoint tree) (leftPoint tree)

noncomputable def siblingPoint (bit : Bool) (tree : (space (RadixMap τ)).Carrier) :
    (space (RadixMap τ)).Carrier :=
  cond bit (leftPoint tree) (rightPoint tree)

noncomputable def mkBranchPoint (here : (space (.sum .unit τ)).Carrier)
    (left right : (space (RadixMap τ)).Carrier) : (space (RadixMap τ)).Carrier :=
  match here with
  | .inl () =>
      if isEmptyPoint left && isEmptyPoint right then emptyPoint τ
      else branchPoint here left right
  | .inr _ => branchPoint here left right

@[trust_claim] theorem isEmptyPoint_eq_true_iff (tree : (space (RadixMap τ)).Carrier) :
    isEmptyPoint tree = true ↔ tree = emptyPoint τ := by
  unfold isEmptyPoint
  cases h : viewPoint tree with
  | inl u =>
      cases u
      exact ⟨fun _ => eq_emptyPoint_of_viewPoint h, fun _ => rfl⟩
  | inr payload =>
      refine ⟨fun contra => Bool.noConfusion contra, fun eq => ?_⟩
      rw [eq, viewPoint_empty] at h
      cases h

@[trust_claim] theorem herePoint_empty : herePoint (emptyPoint τ) = .inl () := by
  unfold herePoint
  rw [viewPoint_empty]

@[trust_claim] theorem leftPoint_empty : leftPoint (emptyPoint τ) = emptyPoint τ := by
  unfold leftPoint
  rw [viewPoint_empty]

@[trust_claim] theorem rightPoint_empty : rightPoint (emptyPoint τ) = emptyPoint τ := by
  unfold rightPoint
  rw [viewPoint_empty]

@[trust_claim] theorem childPoint_empty (bit : Bool) :
    childPoint bit (emptyPoint τ) = emptyPoint τ := by
  cases bit <;> simp [childPoint, leftPoint_empty, rightPoint_empty]

@[trust_claim] theorem herePoint_mkBranch (here : (space (.sum .unit τ)).Carrier)
    (left right : (space (RadixMap τ)).Carrier) :
    herePoint (mkBranchPoint here left right) = here := by
  have brAt : herePoint (branchPoint here left right) = here := by
    unfold herePoint
    rw [viewPoint_branch]
  cases here with
  | inl u =>
      cases u
      dsimp only [mkBranchPoint]
      cases (isEmptyPoint left && isEmptyPoint right)
      · rw [ite_eq_right (fun eq => Bool.noConfusion eq)]
        exact brAt
      · rw [ite_eq_left rfl]
        exact herePoint_empty
  | inr _ =>
      dsimp only [mkBranchPoint]
      exact brAt

@[trust_claim] theorem leftPoint_mkBranch (here : (space (.sum .unit τ)).Carrier)
    (left right : (space (RadixMap τ)).Carrier) :
    leftPoint (mkBranchPoint here left right) = left := by
  have brAt : leftPoint (branchPoint here left right) = left := by
    unfold leftPoint
    rw [viewPoint_branch]
  cases here with
  | inl u =>
      cases u
      dsimp only [mkBranchPoint]
      cases h : (isEmptyPoint left && isEmptyPoint right)
      · rw [ite_eq_right (fun eq => Bool.noConfusion eq)]
        exact brAt
      · have both := Bool.and_eq_true_iff.mp h
        rw [ite_eq_left rfl, (isEmptyPoint_eq_true_iff left).mp both.1, leftPoint_empty]
  | inr _ =>
      dsimp only [mkBranchPoint]
      exact brAt

@[trust_claim] theorem rightPoint_mkBranch (here : (space (.sum .unit τ)).Carrier)
    (left right : (space (RadixMap τ)).Carrier) :
    rightPoint (mkBranchPoint here left right) = right := by
  have brAt : rightPoint (branchPoint here left right) = right := by
    unfold rightPoint
    rw [viewPoint_branch]
  cases here with
  | inl u =>
      cases u
      dsimp only [mkBranchPoint]
      cases h : (isEmptyPoint left && isEmptyPoint right)
      · rw [ite_eq_right (fun eq => Bool.noConfusion eq)]
        exact brAt
      · have both := Bool.and_eq_true_iff.mp h
        rw [ite_eq_left rfl, (isEmptyPoint_eq_true_iff right).mp both.2, rightPoint_empty]
  | inr _ =>
      dsimp only [mkBranchPoint]
      exact brAt

@[trust_claim] theorem childPoint_mkBranch (bit : Bool) (here : (space (.sum .unit τ)).Carrier)
    (left right : (space (RadixMap τ)).Carrier) :
    childPoint bit (mkBranchPoint here left right) = cond bit right left := by
  cases bit <;> simp [childPoint, leftPoint_mkBranch, rightPoint_mkBranch]

/-- Host lookup along a root-first bit list. -/
noncomputable def lookupRev :
    List Bool → (space (RadixMap τ)).Carrier → (space (.sum .unit τ)).Carrier
  | [], tree => herePoint tree
  | bit :: rest, tree => lookupRev rest (childPoint bit tree)

/-- Host optional update along a root-first bit list. -/
noncomputable def setOptRev :
    List Bool → (space (RadixMap τ)).Carrier → (space (.sum .unit τ)).Carrier →
      (space (RadixMap τ)).Carrier
  | [], tree, opt => mkBranchPoint opt (leftPoint tree) (rightPoint tree)
  | false :: rest, tree, opt =>
      mkBranchPoint (herePoint tree) (setOptRev rest (leftPoint tree) opt) (rightPoint tree)
  | true :: rest, tree, opt =>
      mkBranchPoint (herePoint tree) (leftPoint tree) (setOptRev rest (rightPoint tree) opt)

@[trust_claim] theorem lookupRev_empty :
    ∀ path : List Bool, lookupRev path (emptyPoint τ) = .inl ()
  | [] => herePoint_empty
  | bit :: rest => by rw [lookupRev, childPoint_empty]; exact lookupRev_empty rest

@[trust_claim] theorem lookupRev_setOptRev_same :
    ∀ (path : List Bool) (tree : (space (RadixMap τ)).Carrier)
      (opt : (space (.sum .unit τ)).Carrier),
      lookupRev path (setOptRev path tree opt) = opt
  | [], tree, opt => herePoint_mkBranch opt _ _
  | false :: rest, tree, opt => by
      simp [lookupRev, setOptRev, childPoint, leftPoint_mkBranch, lookupRev_setOptRev_same]
  | true :: rest, tree, opt => by
      simp [lookupRev, setOptRev, childPoint, rightPoint_mkBranch, lookupRev_setOptRev_same]

@[trust_claim] theorem lookupRev_setOptRev_ne :
    ∀ (path query : List Bool) (tree : (space (RadixMap τ)).Carrier)
      (opt : (space (.sum .unit τ)).Carrier),
      query ≠ path →
      lookupRev query (setOptRev path tree opt) = lookupRev query tree
  | [], [], _, _, ne => absurd rfl ne
  | [], false :: qRest, tree, opt, _ => by
      simp [lookupRev, setOptRev, childPoint, leftPoint_mkBranch]
  | [], true :: qRest, tree, opt, _ => by
      simp [lookupRev, setOptRev, childPoint, rightPoint_mkBranch]
  | false :: pRest, [], tree, opt, _ => by
      simp [lookupRev, setOptRev, herePoint_mkBranch]
  | true :: pRest, [], tree, opt, _ => by
      simp [lookupRev, setOptRev, herePoint_mkBranch]
  | false :: pRest, false :: qRest, tree, opt, ne => by
      simp only [lookupRev, setOptRev, childPoint, Bool.cond_false, leftPoint_mkBranch]
      exact lookupRev_setOptRev_ne pRest qRest (leftPoint tree) opt (fun h => ne (congrArg _ h))
  | false :: pRest, true :: qRest, tree, opt, _ => by
      simp [lookupRev, setOptRev, childPoint, rightPoint_mkBranch]
  | true :: pRest, false :: qRest, tree, opt, _ => by
      simp [lookupRev, setOptRev, childPoint, leftPoint_mkBranch]
  | true :: pRest, true :: qRest, tree, opt, ne => by
      simp only [lookupRev, setOptRev, childPoint, Bool.cond_true, rightPoint_mkBranch]
      exact lookupRev_setOptRev_ne pRest qRest (rightPoint tree) opt (fun h => ne (congrArg _ h))

/-- Host lookup along Church's `bits` order (root bit at tail). -/
noncomputable def lookupHost (tree : (space (RadixMap τ)).Carrier) (bits : List Bool) :
    (space (.sum .unit τ)).Carrier :=
  lookupRev bits.reverse tree

/-- Host optional update along Church's `bits` order (root bit at tail). -/
noncomputable def setOptHost (tree : (space (RadixMap τ)).Carrier) (bits : List Bool)
    (opt : (space (.sum .unit τ)).Carrier) : (space (RadixMap τ)).Carrier :=
  setOptRev bits.reverse tree opt

private theorem lookupRev_foldr_child :
    ∀ (bits suffix : List Bool) (tree : (space (RadixMap τ)).Carrier),
      lookupRev suffix (bits.foldr childPoint tree) = lookupRev (bits.reverse ++ suffix) tree
  | [], _, _ => rfl
  | bit :: rest, suffix, tree => by
      have step : lookupRev suffix (childPoint bit (rest.foldr childPoint tree)) =
          lookupRev (bit :: suffix) (rest.foldr childPoint tree) := rfl
      rw [List.foldr_cons, step, lookupRev_foldr_child rest (bit :: suffix) tree,
        List.reverse_cons, List.append_assoc, List.singleton_append]

noncomputable def rebuildFramePoint (frame : (space (Frame τ)).Carrier)
    (sub : (space (RadixMap τ)).Carrier) : (space (RadixMap τ)).Carrier :=
  cond frame.1 (mkBranchPoint frame.2.1 frame.2.2 sub) (mkBranchPoint frame.2.1 sub frame.2.2)

noncomputable def descendStepPoint (bit : Bool)
    (state : (space (RadixMap τ)).Carrier × List (space (Frame τ)).Carrier) :
    (space (RadixMap τ)).Carrier × List (space (Frame τ)).Carrier :=
  (childPoint bit state.1, (bit, (herePoint state.1, siblingPoint bit state.1)) :: state.2)

noncomputable def descendRev :
    List Bool → (space (RadixMap τ)).Carrier → List (space (Frame τ)).Carrier →
      (space (RadixMap τ)).Carrier × List (space (Frame τ)).Carrier
  | [], tree, frames => (tree, frames)
  | bit :: rest, tree, frames =>
      descendRev rest (childPoint bit tree)
        ((bit, (herePoint tree, siblingPoint bit tree)) :: frames)

private theorem descendRev_append :
    ∀ (front back : List Bool) (tree : (space (RadixMap τ)).Carrier)
      (frames : List (space (Frame τ)).Carrier),
      descendRev (front ++ back) tree frames =
        let mid := descendRev front tree frames
        descendRev back mid.1 mid.2
  | [], _, _, _ => rfl
  | _ :: rest, back, _tree, _frames => descendRev_append rest back _ _

private theorem foldr_descendStep_eq :
    ∀ (bits : List Bool) (tree : (space (RadixMap τ)).Carrier)
      (frames : List (space (Frame τ)).Carrier),
      bits.foldr descendStepPoint (tree, frames) = descendRev bits.reverse tree frames
  | [], _, _ => rfl
  | bit :: rest, tree, frames => by
      rw [List.foldr_cons, foldr_descendStep_eq rest tree frames, List.reverse_cons,
        descendRev_append]
      rfl

private theorem descendRev_rebuild :
    ∀ (rev : List Bool) (tree : (space (RadixMap τ)).Carrier)
      (frames : List (space (Frame τ)).Carrier) (opt : (space (.sum .unit τ)).Carrier),
      let d := descendRev rev tree frames
      d.2.reverse.foldr rebuildFramePoint (mkBranchPoint opt (leftPoint d.1) (rightPoint d.1)) =
        frames.reverse.foldr rebuildFramePoint (setOptRev rev tree opt)
  | [], _, _, _ => rfl
  | false :: rest, tree, frames, opt => by
      dsimp only [descendRev, childPoint, siblingPoint, Bool.cond_false]
      rw [descendRev_rebuild rest (leftPoint tree) _ opt, List.reverse_cons, List.foldr_append]
      rfl
  | true :: rest, tree, frames, opt => by
      dsimp only [descendRev, childPoint, siblingPoint, Bool.cond_true]
      rw [descendRev_rebuild rest (rightPoint tree) _ opt, List.reverse_cons, List.foldr_append]
      rfl

private def stepPop {α β γ : Type} (f : α → β → β) (_ : γ) (state : β × List α) : β × List α :=
  match state.2 with
  | [] => state
  | head :: tail => (f head state.1, tail)

private theorem foldr_stepPop_reverse {α β γ : Type} (f : α → β → β) :
    ∀ (fuel : List γ) (rev back : List α) (acc : β),
      fuel.length = rev.length →
      fuel.foldr (stepPop f) (acc, rev.reverse ++ back) = (rev.foldr f acc, back)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, len => absurd len (Nat.zero_ne_add_one _)
  | _ :: _, [], _, _, len => absurd len.symm (Nat.zero_ne_add_one _)
  | _ :: fuel, item :: rev, back, acc, len => by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.foldr_cons,
        foldr_stepPop_reverse f fuel rev (item :: back) acc (Nat.succ.inj len)]
      rfl

private theorem foldr_stepPop_self {α β : Type} (f : α → β → β)
    (frames : List α) (acc : β) :
    (frames.foldr (stepPop f) (acc, frames)).1 = frames.reverse.foldr f acc := by
  have h := foldr_stepPop_reverse f frames frames.reverse [] acc (by rw [List.length_reverse])
  rw [List.reverse_reverse, List.append_nil] at h
  exact congrArg Prod.fst h

/-! ### Global meaning bridge -/

section Bridge

variable {context : Ctx}

theorem lookup_head {ty : Ty} {ctx : Ctx}
    (x : (space ty).Carrier) (env : (environment ctx).Carrier) :
    (Space.Types.lookup (context := ty :: ctx) (ty := ty) .head).apply (x, env) = x :=
  rfl

theorem lookup_tail {ty other : Ty} {ctx : Ctx} (v : Var ctx ty)
    (x : (space other).Carrier) (env : (environment ctx).Carrier) :
    (Space.Types.lookup (context := other :: ctx) (ty := ty) (.tail v)).apply (x, env) =
      (Space.Types.lookup v).apply env :=
  rfl

@[trust_claim] theorem emptyVal_apply
    (safe : Safe (emptyVal (context := context) (τ := τ)) Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (emptyVal (context := context) (τ := τ)) safe input = emptyPoint τ := by
  rw [Declared.Combinators.meaning_at]
  exact (Safe.Constructor.construct_apply 0 0 _ _ safe Safe.unit ⟨input, trivial⟩).trans rfl

@[trust_claim] theorem branchVal_apply
    {here : Val context (.sum .unit τ)} {left right : Val context (RadixMap τ)}
    (safe : Safe (branchVal here left right) Measure.Set.univ)
    (hereS : Safe here Measure.Set.univ)
    (leftS : Safe left Measure.Set.univ) (rightS : Safe right Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (branchVal here left right) safe input =
      branchPoint (meaning here hereS input) (meaning left leftS input)
        (meaning right rightS input) := by
  have partS := Safe.pair hereS (Safe.pair leftS rightS)
  rw [Declared.Combinators.meaning_at]
  refine (Safe.Constructor.construct_apply 0 1 _ _ safe partS ⟨input, trivial⟩).trans ?_
  change branchPoint (meaningOn _ _ partS ⟨input, trivial⟩).1
      (meaningOn _ _ partS ⟨input, trivial⟩).2.1
      (meaningOn _ _ partS ⟨input, trivial⟩).2.2 = _
  rw [← Declared.Combinators.meaning_at _ partS,
    pair_apply _ _ partS hereS (Safe.pair leftS rightS),
    pair_apply _ _ (Safe.pair leftS rightS) leftS rightS]

@[trust_claim] theorem viewVal_apply {tree : Val context (RadixMap τ)}
    (safe : Safe (viewVal tree) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (viewVal tree) safe input = viewPoint (meaning tree treeS input) := by
  rw [Declared.Combinators.meaning_at, Declared.Combinators.meaning_at tree treeS]
  exact unrollOn_apply tree safe treeS ⟨input, trivial⟩

@[trust_claim] theorem isEmptyVal_apply {tree : Val context (RadixMap τ)}
    (safe : Safe (isEmptyVal tree) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (isEmptyVal tree) safe input = isEmptyPoint (meaning tree treeS input) := by
  refine (valueSumCases_apply _ _ _ safe (viewVal_safe treeS) (Safe.literal _ _)
      (Safe.literal _ _) input).trans ?_
  rw [Space.Operations.sumCases_apply, viewVal_apply _ treeS]
  unfold isEmptyPoint
  cases viewPoint (meaning tree treeS input) with
  | inl u => exact bool_apply true _ _
  | inr payload => exact bool_apply false _ _

@[trust_claim] theorem hereVal_apply {tree : Val context (RadixMap τ)}
    (safe : Safe (hereVal tree) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (hereVal tree) safe input = herePoint (meaning tree treeS input) := by
  refine (valueSumCases_apply _ _ _ safe (viewVal_safe treeS) (Safe.inl Safe.unit)
      (Safe.projectFirst (Safe.var _)) input).trans ?_
  rw [Space.Operations.sumCases_apply, viewVal_apply _ treeS]
  unfold herePoint
  cases viewPoint (meaning tree treeS input) with
  | inl u =>
      cases u
      exact (inl_apply _ _ Safe.unit _).trans (congrArg Sum.inl (unit_apply _ _))
  | inr payload =>
      exact (projectFirst_apply _ _ (Safe.var _) _).trans (congrArg Prod.fst (var_apply _ _ _))

@[trust_claim] theorem leftVal_apply {tree : Val context (RadixMap τ)}
    (safe : Safe (leftVal tree) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (leftVal tree) safe input = leftPoint (meaning tree treeS input) := by
  refine (valueSumCases_apply _ _ _ safe (viewVal_safe treeS) emptyVal_safe
      (Safe.projectFirst (Safe.projectSecond (Safe.var _))) input).trans ?_
  rw [Space.Operations.sumCases_apply, viewVal_apply _ treeS]
  unfold leftPoint
  cases viewPoint (meaning tree treeS input) with
  | inl u =>
      cases u
      exact emptyVal_apply _ _
  | inr payload =>
      exact (projectFirst_apply _ _ (Safe.projectSecond (Safe.var _)) _).trans
        (congrArg Prod.fst ((projectSecond_apply _ _ (Safe.var _) _).trans
          (congrArg Prod.snd (var_apply _ _ _))))

@[trust_claim] theorem rightVal_apply {tree : Val context (RadixMap τ)}
    (safe : Safe (rightVal tree) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (rightVal tree) safe input = rightPoint (meaning tree treeS input) := by
  refine (valueSumCases_apply _ _ _ safe (viewVal_safe treeS) emptyVal_safe
      (Safe.projectSecond (Safe.projectSecond (Safe.var _))) input).trans ?_
  rw [Space.Operations.sumCases_apply, viewVal_apply _ treeS]
  unfold rightPoint
  cases viewPoint (meaning tree treeS input) with
  | inl u =>
      cases u
      exact emptyVal_apply _ _
  | inr payload =>
      exact (projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)) _).trans
        (congrArg Prod.snd ((projectSecond_apply _ _ (Safe.var _) _).trans
          (congrArg Prod.snd (var_apply _ _ _))))

@[trust_claim] theorem childVal_apply {bit : Val context .bool}
    {tree : Val context (RadixMap τ)}
    (safe : Safe (childVal bit tree) Measure.Set.univ)
    (bitS : Safe bit Measure.Set.univ) (treeS : Safe tree Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (childVal bit tree) safe input =
      childPoint (meaning bit bitS input) (meaning tree treeS input) := by
  let branchCtx := .product (.sum .unit τ) (.product (RadixMap τ) (RadixMap τ)) :: context
  have branchArmS : Safe
      (Phrase.ite (bit.weaken _)
        (.projectSecond (.projectSecond (.var .head)))
        (.projectFirst (.projectSecond (.var .head))) : Val branchCtx (RadixMap τ))
      Measure.Set.univ :=
    Safe.ite (Safe.rename _ _ bitS)
      (Safe.projectSecond (Safe.projectSecond (Safe.var _)))
      (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
  refine (valueSumCases_apply _ _ _ safe (viewVal_safe treeS) emptyVal_safe
      branchArmS input).trans ?_
  rw [Space.Operations.sumCases_apply, viewVal_apply _ treeS]
  cases h : viewPoint (meaning tree treeS input) with
  | inl u =>
      cases u
      dsimp only
      have eqTree : meaning tree treeS input = emptyPoint τ := eq_emptyPoint_of_viewPoint h
      rw [eqTree, childPoint_empty]
      exact emptyVal_apply _ _
  | inr payload =>
      dsimp only
      have bAt : meaning (bit.weaken _) (Safe.rename _ _ bitS) (payload, input) =
          meaning bit bitS input :=
        rename_at bit bitS (Renaming.weaken _) (Safe.rename _ _ bitS) (payload, input) input
          (fun _ => rfl)
      rw [ite_apply _ _ _ branchArmS (Safe.rename _ _ bitS)
          (Safe.projectSecond (Safe.projectSecond (Safe.var _)))
          (Safe.projectFirst (Safe.projectSecond (Safe.var _))),
        bAt,
        projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)),
        projectFirst_apply _ _ (Safe.projectSecond (Safe.var _)),
        projectSecond_apply _ _ (Safe.var _), var_apply]
      unfold childPoint leftPoint rightPoint
      rw [h]
      cases meaning bit bitS input <;> rfl

@[trust_claim] theorem mkBranchVal_apply
    {here : Val context (.sum .unit τ)} {left right : Val context (RadixMap τ)}
    (safe : Safe (mkBranchVal here left right) Measure.Set.univ)
    (hereS : Safe here Measure.Set.univ)
    (leftS : Safe left Measure.Set.univ) (rightS : Safe right Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (mkBranchVal here left right) safe input =
      mkBranchPoint (meaning here hereS input) (meaning left leftS input)
        (meaning right rightS input) := by
  let innerCtx := RadixMap τ :: RadixMap τ :: .sum .unit τ :: context
  have leftS0 : Safe
      (Phrase.ite (isEmptyVal (.var (.tail (.tail .head))))
        (.ite (isEmptyVal (.var (.tail .head)))
          emptyVal
          (branchVal (.inl .unit) (.var (.tail (.tail .head))) (.var (.tail .head))))
        (branchVal (.inl .unit) (.var (.tail (.tail .head))) (.var (.tail .head))) :
        Val (.unit :: innerCtx) (RadixMap τ))
      Measure.Set.univ :=
    Safe.ite (isEmptyVal_safe (Safe.var _))
      (Safe.ite (isEmptyVal_safe (Safe.var _))
        emptyVal_safe
        (branchVal_safe (Safe.inl Safe.unit) (Safe.var _) (Safe.var _)))
      (branchVal_safe (Safe.inl Safe.unit) (Safe.var _) (Safe.var _))
  have rightS0 : Safe
      (branchVal (.inr (.var .head)) (.var (.tail (.tail .head))) (.var (.tail .head)) :
        Val (τ :: innerCtx) (RadixMap τ))
      Measure.Set.univ :=
    branchVal_safe (Safe.inr (Safe.var _)) (Safe.var _) (Safe.var _)
  have bodyS : Safe
      (Phrase.valueSumCases (.var (.tail (.tail .head)))
        (.ite (isEmptyVal (.var (.tail (.tail .head))))
          (.ite (isEmptyVal (.var (.tail .head)))
            emptyVal
            (branchVal (.inl .unit) (.var (.tail (.tail .head))) (.var (.tail .head))))
          (branchVal (.inl .unit) (.var (.tail (.tail .head))) (.var (.tail .head))))
        (branchVal (.inr (.var .head)) (.var (.tail (.tail .head))) (.var (.tail .head))) :
        Val innerCtx (RadixMap τ))
      Measure.Set.univ :=
    Safe.valueSumCases (Safe.var _) leftS0 rightS0
  have f1 := Safe.lam (Safe.lam (Safe.lam bodyS))
  have a1 := Safe.app f1 hereS
  have a2 := Safe.app a1 leftS
  refine (app_apply _ _ safe a2 rightS input).trans ?_
  rw [app_apply _ _ a2 a1 leftS, app_apply _ _ a1 f1 hereS,
    lam_apply _ f1 (Safe.lam (Safe.lam bodyS)),
    lam_apply _ (Safe.lam (Safe.lam bodyS)) (Safe.lam bodyS),
    lam_apply _ (Safe.lam bodyS) bodyS]
  generalize (meaning here hereS input : (space (.sum .unit τ)).Carrier) = hVal
  generalize (meaning left leftS input : (space (RadixMap τ)).Carrier) = lVal
  generalize (meaning right rightS input : (space (RadixMap τ)).Carrier) = rVal
  rw [valueSumCases_apply _ _ _ bodyS (Safe.var _) leftS0 rightS0,
    Space.Operations.sumCases_apply, var_apply, lookup_tail, lookup_tail, lookup_head]
  cases hVal with
  | inl u =>
      cases u
      dsimp only [mkBranchPoint]
      have brS : Safe
          (branchVal (.inl .unit) (.var (.tail (.tail .head))) (.var (.tail .head)) :
            Val (.unit :: innerCtx) (RadixMap τ))
          Measure.Set.univ :=
        branchVal_safe (Safe.inl Safe.unit) (Safe.var _) (Safe.var _)
      have innerIteS : Safe
          (Phrase.ite (isEmptyVal (.var (.tail .head))) emptyVal
            (branchVal (.inl .unit) (.var (.tail (.tail .head))) (.var (.tail .head))) :
            Val (.unit :: innerCtx) (RadixMap τ))
          Measure.Set.univ :=
        Safe.ite (isEmptyVal_safe (Safe.var _)) emptyVal_safe brS
      rw [ite_apply _ _ _ leftS0 (isEmptyVal_safe (Safe.var _)) innerIteS brS,
        isEmptyVal_apply _ (Safe.var _), var_apply, lookup_tail, lookup_tail, lookup_head]
      cases isEmptyPoint lVal
      · rw [Bool.false_and, Bool.cond_false, ite_eq_right (fun eq => Bool.noConfusion eq),
          branchVal_apply _ (Safe.inl Safe.unit) (Safe.var _) (Safe.var _),
          inl_apply _ _ Safe.unit, unit_apply, var_apply, var_apply]
        rfl
      · rw [Bool.true_and, Bool.cond_true,
          ite_apply _ _ _ innerIteS (isEmptyVal_safe (Safe.var _)) emptyVal_safe brS,
          isEmptyVal_apply _ (Safe.var _), var_apply, lookup_tail, lookup_head]
        cases isEmptyPoint rVal
        · rw [Bool.cond_false, ite_eq_right (fun eq => Bool.noConfusion eq),
            branchVal_apply _ (Safe.inl Safe.unit) (Safe.var _) (Safe.var _),
            inl_apply _ _ Safe.unit, unit_apply, var_apply, var_apply]
          rfl
        · rw [Bool.cond_true, ite_eq_left rfl]
          exact emptyVal_apply _ _
  | inr val =>
      dsimp only [mkBranchPoint]
      rw [branchVal_apply _ (Safe.inr (Safe.var _)) (Safe.var _) (Safe.var _),
        inr_apply _ _ (Safe.var _), var_apply, var_apply, var_apply]
      rfl

@[trust_claim] theorem subtreeVal_apply {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)}
    (safe : Safe (subtreeVal tree bits) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (subtreeVal tree bits) safe input =
      (FirstOrder.List.decode (meaning bits bitsS input)).foldr childPoint
        (meaning tree treeS input) := by
  have bodyS : Safe (childVal (.var (.tail .head)) (.var .head) :
      Val (RadixMap τ :: .bool :: context) (RadixMap τ)) Measure.Set.univ :=
    childVal_safe (Safe.var _) (Safe.var _)
  refine (listFold_apply _ _ _ safe (Safe.lam (Safe.lam bodyS)) treeS bitsS input).trans ?_
  refine congrArg (fun step => List.foldr step (meaning tree treeS input) _)
    (funext fun b => funext fun sub => ?_)
  rw [lam_apply _ (Safe.lam (Safe.lam bodyS)) (Safe.lam bodyS),
    lam_apply _ (Safe.lam bodyS) bodyS,
    childVal_apply _ (Safe.var _) (Safe.var _), var_apply, var_apply]
  rfl

/-- `lookup?` evaluates to `lookupHost` on the carrier. -/
@[trust_claim] theorem lookup?_apply {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)}
    (safe : Safe (lookup? tree bits) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (lookup? tree bits) safe input =
      lookupHost (meaning tree treeS input)
        (FirstOrder.List.decode (meaning bits bitsS input)) := by
  refine (hereVal_apply safe (subtreeVal_safe treeS bitsS) input).trans ?_
  rw [subtreeVal_apply _ treeS bitsS]
  unfold lookupHost
  have h := lookupRev_foldr_child
    (FirstOrder.List.decode (meaning bits bitsS input)) [] (meaning tree treeS input)
  rw [List.append_nil] at h
  exact h

@[trust_claim] theorem lookupD_apply {fallback : Val context τ}
    {tree : Val context (RadixMap τ)} {bits : Val context (.list .bool)}
    (safe : Safe (lookupD fallback tree bits) Measure.Set.univ)
    (fallbackS : Safe fallback Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (lookupD fallback tree bits) safe input =
      match lookupHost (meaning tree treeS input)
          (FirstOrder.List.decode (meaning bits bitsS input)) with
      | .inl () => meaning fallback fallbackS input
      | .inr val => val := by
  refine (valueSumCases_apply _ _ _ safe (lookup?_safe treeS bitsS)
      (Safe.rename _ _ fallbackS) (Safe.var _) input).trans ?_
  rw [Space.Operations.sumCases_apply, lookup?_apply _ treeS bitsS]
  cases lookupHost (meaning tree treeS input)
      (FirstOrder.List.decode (meaning bits bitsS input)) with
  | inl u =>
      cases u
      exact rename_at fallback fallbackS (Renaming.weaken .unit) (Safe.rename _ _ fallbackS)
        ((), input) input (fun _ => rfl)
  | inr val => exact var_apply _ _ _

private theorem descendStepVal_apply
    (safe : Safe (descendStepVal (context := context) (τ := τ)) Measure.Set.univ)
    (state : (space (.product (RadixMap τ) (.list (Frame τ)))).Carrier)
    (bit : Bool) (input : (environment context).Carrier) :
    meaning descendStepVal safe (state, bit, input) =
      let stepped := descendStepPoint bit (state.1, FirstOrder.List.decode state.2)
      (stepped.1, FirstOrder.List.encode stepped.2) := by
  let stepCtx := .product (RadixMap τ) (.list (Frame τ)) :: .bool :: context
  let emptyCtx := .unit :: stepCtx
  let branchCtx := .product (.sum .unit τ) (.product (RadixMap τ) (RadixMap τ)) :: stepCtx
  have emptyFrameS : Safe
      (Phrase.pair (.var (.tail (.tail .head))) (.pair (.inl .unit) emptyVal) :
        Val emptyCtx (Frame τ))
      Measure.Set.univ :=
    Safe.pair (Safe.var _) (Safe.pair (Safe.inl Safe.unit) emptyVal_safe)
  have emptyListS : Safe
      (Phrase.listCons
        (.pair (.var (.tail (.tail .head))) (.pair (.inl .unit) emptyVal))
        (.projectSecond (.var (.tail .head))) : Val emptyCtx (.list (Frame τ)))
      Measure.Set.univ :=
    Safe.listCons emptyFrameS (Safe.projectSecond (Safe.var _))
  have emptyArmS : Safe
      (Phrase.pair emptyVal
        (.listCons
          (.pair (.var (.tail (.tail .head))) (.pair (.inl .unit) emptyVal))
          (.projectSecond (.var (.tail .head)))) :
        Val emptyCtx (.product (RadixMap τ) (.list (Frame τ))))
      Measure.Set.univ :=
    Safe.pair emptyVal_safe emptyListS
  have childIteS : Safe
      (Phrase.ite (.var (.tail (.tail .head)))
        (.projectSecond (.projectSecond (.var .head)))
        (.projectFirst (.projectSecond (.var .head))) : Val branchCtx (RadixMap τ))
      Measure.Set.univ :=
    Safe.ite (Safe.var _)
      (Safe.projectSecond (Safe.projectSecond (Safe.var _)))
      (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
  have sibIteS : Safe
      (Phrase.ite (.var (.tail (.tail .head)))
        (.projectFirst (.projectSecond (.var .head)))
        (.projectSecond (.projectSecond (.var .head))) : Val branchCtx (RadixMap τ))
      Measure.Set.univ :=
    Safe.ite (Safe.var _)
      (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
      (Safe.projectSecond (Safe.projectSecond (Safe.var _)))
  have innerPairS : Safe
      (Phrase.pair (.projectFirst (.var .head))
        (.ite (.var (.tail (.tail .head)))
          (.projectFirst (.projectSecond (.var .head)))
          (.projectSecond (.projectSecond (.var .head)))) :
        Val branchCtx (.product (.sum .unit τ) (RadixMap τ)))
      Measure.Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var _)) sibIteS
  have branchFrameS : Safe
      (Phrase.pair (.var (.tail (.tail .head)))
        (.pair (.projectFirst (.var .head))
          (.ite (.var (.tail (.tail .head)))
            (.projectFirst (.projectSecond (.var .head)))
            (.projectSecond (.projectSecond (.var .head))))) :
        Val branchCtx (Frame τ))
      Measure.Set.univ :=
    Safe.pair (Safe.var _) innerPairS
  have branchListS : Safe
      (Phrase.listCons
        (.pair (.var (.tail (.tail .head)))
          (.pair (.projectFirst (.var .head))
            (.ite (.var (.tail (.tail .head)))
              (.projectFirst (.projectSecond (.var .head)))
              (.projectSecond (.projectSecond (.var .head))))))
        (.projectSecond (.var (.tail .head))) : Val branchCtx (.list (Frame τ)))
      Measure.Set.univ :=
    Safe.listCons branchFrameS (Safe.projectSecond (Safe.var _))
  have branchArmS : Safe
      (Phrase.pair
        (.ite (.var (.tail (.tail .head)))
          (.projectSecond (.projectSecond (.var .head)))
          (.projectFirst (.projectSecond (.var .head))))
        (.listCons
          (.pair (.var (.tail (.tail .head)))
            (.pair (.projectFirst (.var .head))
              (.ite (.var (.tail (.tail .head)))
                (.projectFirst (.projectSecond (.var .head)))
                (.projectSecond (.projectSecond (.var .head))))))
          (.projectSecond (.var (.tail .head)))) :
        Val branchCtx (.product (RadixMap τ) (.list (Frame τ))))
      Measure.Set.univ :=
    Safe.pair childIteS branchListS
  refine (valueSumCases_apply _ _ _ safe (viewVal_safe (Safe.projectFirst (Safe.var _)))
      emptyArmS branchArmS (state, bit, input)).trans ?_
  rw [Space.Operations.sumCases_apply, viewVal_apply _ (Safe.projectFirst (Safe.var _)),
    projectFirst_apply _ _ (Safe.var _), var_apply, lookup_head]
  cases h : viewPoint state.1 with
  | inl u =>
      cases u
      dsimp only
      have eqTree : state.1 = emptyPoint τ := eq_emptyPoint_of_viewPoint h
      rw [eqTree, pair_apply _ _ emptyArmS emptyVal_safe emptyListS, emptyVal_apply,
        listCons_apply _ _ emptyListS emptyFrameS (Safe.projectSecond (Safe.var _)),
        pair_apply _ _ emptyFrameS (Safe.var _) (Safe.pair (Safe.inl Safe.unit) emptyVal_safe),
        pair_apply _ _ (Safe.pair (Safe.inl Safe.unit) emptyVal_safe) (Safe.inl Safe.unit)
          emptyVal_safe,
        emptyVal_apply,
        projectSecond_apply _ _ (Safe.var _), var_apply, var_apply]
      repeat rw [lookup_tail]
      repeat rw [lookup_head]
      rw [inl_apply _ _ Safe.unit, unit_apply]
      unfold descendStepPoint siblingPoint
      rw [childPoint_empty, herePoint_empty, leftPoint_empty, rightPoint_empty]
      cases bit <;> rfl
  | inr payload =>
      dsimp only
      rw [pair_apply _ _ branchArmS childIteS branchListS,
        ite_apply _ _ _ childIteS (Safe.var _)
          (Safe.projectSecond (Safe.projectSecond (Safe.var _)))
          (Safe.projectFirst (Safe.projectSecond (Safe.var _))),
        listCons_apply _ _ branchListS branchFrameS (Safe.projectSecond (Safe.var _)),
        pair_apply _ _ branchFrameS (Safe.var _) innerPairS,
        pair_apply _ _ innerPairS (Safe.projectFirst (Safe.var _)) sibIteS,
        ite_apply _ _ _ sibIteS (Safe.var _)
          (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
          (Safe.projectSecond (Safe.projectSecond (Safe.var _))),
        projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)),
        projectFirst_apply _ _ (Safe.projectSecond (Safe.var _)),
        projectSecond_apply _ _ (Safe.var _),
        projectFirst_apply _ _ (Safe.var _),
        projectSecond_apply _ _ (Safe.var _),
        var_apply, var_apply, var_apply]
      repeat rw [lookup_tail]
      repeat rw [lookup_head]
      unfold descendStepPoint childPoint siblingPoint herePoint leftPoint rightPoint
      rw [h]
      cases bit <;> rfl

@[trust_claim] theorem descendVal_apply {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)}
    (safe : Safe (descendVal tree bits) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (descendVal tree bits) safe input =
      ((descendRev (FirstOrder.List.decode (meaning bits bitsS input)).reverse
          (meaning tree treeS input) []).1,
        FirstOrder.List.encode
          (descendRev (FirstOrder.List.decode (meaning bits bitsS input)).reverse
            (meaning tree treeS input) []).2) := by
  refine (listFold_apply _ _ _ safe (Safe.lam (Safe.lam descendStepVal_safe))
      (Safe.pair treeS Safe.listNil) bitsS input).trans ?_
  rw [pair_apply _ _ (Safe.pair treeS Safe.listNil) treeS Safe.listNil, listNil_apply,
    ← foldr_descendStep_eq]
  generalize FirstOrder.List.decode (meaning bits bitsS input) = bitList
  induction bitList with
  | nil => rfl
  | cons b rest ih =>
      rw [List.foldr_cons, ih,
        lam_apply _ (Safe.lam (Safe.lam descendStepVal_safe)) (Safe.lam descendStepVal_safe),
        lam_apply _ (Safe.lam descendStepVal_safe) descendStepVal_safe,
        descendStepVal_apply, FirstOrder.List.decode_encode, List.foldr_cons]

@[trust_claim] theorem rebuildFrameVal_apply
    {frame : Val context (Frame τ)} {sub : Val context (RadixMap τ)}
    (safe : Safe (rebuildFrameVal frame sub) Measure.Set.univ)
    (frameS : Safe frame Measure.Set.univ) (subS : Safe sub Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (rebuildFrameVal frame sub) safe input =
      rebuildFramePoint (meaning frame frameS input) (meaning sub subS input) := by
  let bodyCtx := RadixMap τ :: Frame τ :: context
  have bodyS : Safe
      (Phrase.ite (.projectFirst (.var (.tail .head)))
        (mkBranchVal (.projectFirst (.projectSecond (.var (.tail .head))))
          (.projectSecond (.projectSecond (.var (.tail .head)))) (.var .head))
        (mkBranchVal (.projectFirst (.projectSecond (.var (.tail .head))))
          (.var .head) (.projectSecond (.projectSecond (.var (.tail .head))))) :
        Val bodyCtx (RadixMap τ))
      Measure.Set.univ :=
    Safe.ite (Safe.projectFirst (Safe.var _))
      (mkBranchVal_safe (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
        (Safe.projectSecond (Safe.projectSecond (Safe.var _))) (Safe.var _))
      (mkBranchVal_safe (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
        (Safe.var _) (Safe.projectSecond (Safe.projectSecond (Safe.var _))))
  have f1 := Safe.lam (Safe.lam bodyS)
  have a1 := Safe.app f1 frameS
  refine (app_apply _ _ safe a1 subS input).trans ?_
  rw [app_apply _ _ a1 f1 frameS,
    lam_apply _ f1 (Safe.lam bodyS), lam_apply _ (Safe.lam bodyS) bodyS,
    ite_apply _ _ _ bodyS (Safe.projectFirst (Safe.var _))
      (mkBranchVal_safe (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
        (Safe.projectSecond (Safe.projectSecond (Safe.var _))) (Safe.var _))
      (mkBranchVal_safe (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
        (Safe.var _) (Safe.projectSecond (Safe.projectSecond (Safe.var _)))),
    mkBranchVal_apply _ (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
      (Safe.projectSecond (Safe.projectSecond (Safe.var _))) (Safe.var _),
    mkBranchVal_apply _ (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
      (Safe.var _) (Safe.projectSecond (Safe.projectSecond (Safe.var _))),
    projectFirst_apply _ _ (Safe.var _),
    projectFirst_apply _ _ (Safe.projectSecond (Safe.var _)),
    projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)),
    projectSecond_apply _ _ (Safe.var _),
    var_apply, var_apply]
  rfl

abbrev Rebuilder.Action (τ : Ty) :=
  (space (Frame τ)).Carrier → (space (RadixMap τ)).Carrier → (space (RadixMap τ)).Carrier

def Rebuilder.Denotes (b : Rebuilder τ) (act : Rebuilder.Action τ) : Prop :=
  ∀ {ctx : Ctx} {frame : Val ctx (Frame τ)} {sub : Val ctx (RadixMap τ)}
    (s : Safe (b.apply frame sub) Measure.Set.univ) (hs : Safe frame Measure.Set.univ)
    (ht : Safe sub Measure.Set.univ) (input : (environment ctx).Carrier),
    meaning (b.apply frame sub) s input = act (meaning frame hs input) (meaning sub ht input)

@[trust_claim] theorem plain_denotes : (plain τ).Denotes rebuildFramePoint :=
  fun s hs ht input => rebuildFrameVal_apply s hs ht input

private theorem Rebuilder.Denotes.pop {b : Rebuilder τ} {act : Action τ}
    (law : b.Denotes act) (ok : b.Valid)
    (safe : Safe (b.pop (context := context)) Measure.Set.univ)
    (state : (space (.product (RadixMap τ) (.list (Frame τ)))).Carrier)
    (fuelItem : (space (Frame τ)).Carrier) (input : (environment context).Carrier) :
    meaning b.pop safe (state, fuelItem, input) =
      let stepped := stepPop act fuelItem (state.1, FirstOrder.List.decode state.2)
      (stepped.1, FirstOrder.List.encode stepped.2) := by
  let popCtx := .product (RadixMap τ) (.list (Frame τ)) :: Frame τ :: context
  let consCtx := .product (Frame τ) (.list (Frame τ)) :: popCtx
  have rightArmS : Safe
      (Phrase.pair
        (b.apply (.projectFirst (.var .head)) (.projectFirst (.var (.tail .head))))
        (.projectSecond (.var .head)) :
        Val consCtx (.product (RadixMap τ) (.list (Frame τ))))
      Measure.Set.univ :=
    Safe.pair
      (ok (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _))
  refine (valueSumCases_apply _ _ _ safe (Safe.listView (Safe.projectSecond (Safe.var _)))
      (Safe.var _) rightArmS (state, fuelItem, input)).trans ?_
  rw [Space.Operations.sumCases_apply]
  have lvEq : meaning (Phrase.listView (.projectSecond (.var .head)) :
        Val popCtx (.sum .unit (.product (Frame τ) (.list (Frame τ)))))
        (Safe.listView (Safe.projectSecond (Safe.var _))) (state, fuelItem, input) =
      (match FirstOrder.List.decode state.2 with
      | [] => (.inl () : (space (.sum .unit (.product (Frame τ) (.list (Frame τ))))).Carrier)
      | head :: tail =>
        (.inr (head, FirstOrder.List.encode tail) :
          (space (.sum .unit (.product (Frame τ) (.list (Frame τ))))).Carrier)) := by
    refine (listView_apply _ _ (Safe.projectSecond (Safe.var _)) _).trans ?_
    rw [projectSecond_apply _ _ (Safe.var _), var_apply, lookup_head]
    cases FirstOrder.List.decode state.2 <;> rfl
  rw [lvEq]
  unfold stepPop
  cases h : FirstOrder.List.decode state.2 with
  | nil =>
      dsimp only
      rw [var_apply, lookup_tail, lookup_head]
      exact Prod.ext rfl ((FirstOrder.List.encode_decode state.2).symm.trans
        (congrArg FirstOrder.List.encode h))
  | cons head tail =>
      dsimp only
      rw [pair_apply _ _ rightArmS
          (ok (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)))
          (Safe.projectSecond (Safe.var _)),
        law _ (Safe.projectFirst (Safe.var _)) (Safe.projectFirst (Safe.var _)),
        projectFirst_apply _ _ (Safe.var _),
        projectFirst_apply _ _ (Safe.var _),
        projectSecond_apply _ _ (Safe.var _),
        var_apply, var_apply]
      repeat rw [lookup_tail]
      repeat rw [lookup_head]

@[trust_claim] theorem Rebuilder.Denotes.rebuild {b : Rebuilder τ} {act : Action τ}
    (law : b.Denotes act) (ok : b.Valid)
    {leaf : Val context (RadixMap τ)} {frames : Val context (.list (Frame τ))}
    (safe : Safe (b.rebuild leaf frames) Measure.Set.univ)
    (leafS : Safe leaf Measure.Set.univ) (framesS : Safe frames Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (b.rebuild leaf frames) safe input =
      (FirstOrder.List.decode (meaning frames framesS input)).reverse.foldr
        act (meaning leaf leafS input) := by
  have leafWknS : Safe (leaf.weaken (.list (Frame τ))) Measure.Set.univ :=
    Safe.rename _ _ leafS
  have initPairS : Safe
      (Phrase.pair (leaf.weaken (.list (Frame τ))) (.var .head) :
        Val (.list (Frame τ) :: context) (.product (RadixMap τ) (.list (Frame τ))))
      Measure.Set.univ :=
    Safe.pair leafWknS (Safe.var _)
  have foldS : Safe
      (Phrase.listFold (.lam (.lam b.pop))
        (.pair (leaf.weaken (.list (Frame τ))) (.var .head)) (.var .head) :
        Val (.list (Frame τ) :: context) (.product (RadixMap τ) (.list (Frame τ))))
      Measure.Set.univ :=
    Safe.listFold (Safe.lam (Safe.lam ok.pop)) initPairS (Safe.var _)
  have appS := Safe.app (Safe.lam foldS) framesS
  refine (projectFirst_apply _ safe appS input).trans ?_
  rw [app_apply _ _ appS (Safe.lam foldS) framesS,
    lam_apply _ (Safe.lam foldS) foldS,
    listFold_apply _ _ _ foldS (Safe.lam (Safe.lam ok.pop)) initPairS (Safe.var _),
    pair_apply (leaf.weaken (.list (Frame τ))) (.var .head) initPairS leafWknS (Safe.var _),
    Safe.Meaning.weaken leaf leafS leafWknS _ input,
    var_apply, lookup_head]
  generalize (meaning frames framesS input : (space (.list (Frame τ))).Carrier) = rawFrames
  generalize (meaning leaf leafS input : (space (RadixMap τ)).Carrier) = leafPoint
  suffices ∀ fuel : List (space (Frame τ)).Carrier,
      List.foldr
          (fun head rest =>
            (((meaning (Phrase.lam (Phrase.lam
                  (b.pop (context := .list (Frame τ) :: context))))
                (Safe.lam (Safe.lam ok.pop))).apply (rawFrames, input)).apply head).apply
              rest)
          (leafPoint, rawFrames) fuel =
        let s := fuel.foldr (stepPop act)
          (leafPoint, FirstOrder.List.decode rawFrames)
        (s.1, FirstOrder.List.encode s.2) by
    rw [this (FirstOrder.List.decode rawFrames)]
    exact foldr_stepPop_self act (FirstOrder.List.decode rawFrames) leafPoint
  intro fuel
  induction fuel with
  | nil => exact Prod.ext rfl (FirstOrder.List.encode_decode rawFrames).symm
  | cons head rest ih =>
      rw [List.foldr_cons, ih,
        lam_apply _ (Safe.lam (Safe.lam ok.pop)) (Safe.lam ok.pop),
        lam_apply _ (Safe.lam ok.pop) ok.pop,
        law.pop ok, FirstOrder.List.decode_encode, List.foldr_cons]

@[trust_claim] theorem rebuildVal_apply
    {leaf : Val context (RadixMap τ)} {frames : Val context (.list (Frame τ))}
    (safe : Safe (rebuildVal leaf frames) Measure.Set.univ)
    (leafS : Safe leaf Measure.Set.univ) (framesS : Safe frames Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (rebuildVal leaf frames) safe input =
      (FirstOrder.List.decode (meaning frames framesS input)).reverse.foldr
        rebuildFramePoint (meaning leaf leafS input) :=
  plain_denotes.rebuild plain_valid safe leafS framesS input

/-- `setOpt` evaluates to `setOptHost` on the carrier. -/
@[trust_claim] theorem setOpt_apply {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)} {opt : Val context (.sum .unit τ)}
    (safe : Safe (setOpt tree bits opt) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (optS : Safe opt Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (setOpt tree bits opt) safe input =
      setOptHost (meaning tree treeS input)
        (FirstOrder.List.decode (meaning bits bitsS input))
        (meaning opt optS input) := by
  let dCtx := .product (RadixMap τ) (.list (Frame τ)) :: context
  have optWknS : Safe (opt.weaken (.product (RadixMap τ) (.list (Frame τ)))) Measure.Set.univ :=
    Safe.rename _ _ optS
  have bodyS : Safe
      (rebuildVal
        (mkBranchVal (opt.weaken _)
          (leftVal (.projectFirst (.var .head)))
          (rightVal (.projectFirst (.var .head))))
        (.projectSecond (.var .head)) : Val dCtx (RadixMap τ))
      Measure.Set.univ :=
    rebuildVal_safe
      (mkBranchVal_safe optWknS
        (leftVal_safe (Safe.projectFirst (Safe.var _)))
        (rightVal_safe (Safe.projectFirst (Safe.var _))))
      (Safe.projectSecond (Safe.var _))
  refine (app_apply _ _ safe (Safe.lam bodyS) (descendVal_safe treeS bitsS) input).trans ?_
  rw [lam_apply _ (Safe.lam bodyS) bodyS,
    descendVal_apply _ treeS bitsS,
    rebuildVal_apply bodyS
      (mkBranchVal_safe optWknS
        (leftVal_safe (Safe.projectFirst (Safe.var _)))
        (rightVal_safe (Safe.projectFirst (Safe.var _))))
      (Safe.projectSecond (Safe.var _)),
    mkBranchVal_apply (here := opt.weaken _) _ optWknS
      (leftVal_safe (Safe.projectFirst (Safe.var _)))
      (rightVal_safe (Safe.projectFirst (Safe.var _))),
    Safe.Meaning.weaken opt optS optWknS _ input,
    leftVal_apply _ (Safe.projectFirst (Safe.var _)),
    rightVal_apply _ (Safe.projectFirst (Safe.var _)),
    projectFirst_apply _ _ (Safe.var _),
    projectSecond_apply _ _ (Safe.var _),
    var_apply, lookup_head, FirstOrder.List.decode_encode]
  exact descendRev_rebuild
    (FirstOrder.List.decode (meaning bits bitsS input)).reverse
    (meaning tree treeS input) [] (meaning opt optS input)

/-! ### Public finite-map equations -/

/-- Looking up any key in the empty radix map returns `inl ()`. -/
@[trust_claim] theorem lookup_empty {bits : Val context (.list .bool)}
    (bitsS : Safe bits Measure.Set.univ)
    (safe : Safe (lookup? (emptyVal (τ := τ)) bits) Measure.Set.univ :=
      lookup?_safe emptyVal_safe bitsS)
    (input : (environment context).Carrier) :
    meaning (lookup? (emptyVal (τ := τ)) bits) safe input = .inl () := by
  rw [lookup?_apply safe emptyVal_safe bitsS, emptyVal_apply]
  exact lookupRev_empty _

@[trust_claim] theorem lookup_setOpt_same {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)} {opt : Val context (.sum .unit τ)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ) (optS : Safe opt Measure.Set.univ)
    (safe : Safe (lookup? (setOpt tree bits opt) query) Measure.Set.univ :=
      lookup?_safe (setOpt_safe treeS bitsS optS) queryS)
    (input : (environment context).Carrier)
    (same : FirstOrder.List.decode (meaning query queryS input) =
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (setOpt tree bits opt) query) safe input = meaning opt optS input := by
  rw [lookup?_apply safe (setOpt_safe treeS bitsS optS) queryS,
    setOpt_apply _ treeS bitsS optS, same]
  exact lookupRev_setOptRev_same _ _ _

@[trust_claim] theorem lookup_setOpt_ne {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)} {opt : Val context (.sum .unit τ)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ) (optS : Safe opt Measure.Set.univ)
    (safe : Safe (lookup? (setOpt tree bits opt) query) Measure.Set.univ :=
      lookup?_safe (setOpt_safe treeS bitsS optS) queryS)
    (baseSafe : Safe (lookup? tree query) Measure.Set.univ := lookup?_safe treeS queryS)
    (input : (environment context).Carrier)
    (different : FirstOrder.List.decode (meaning query queryS input) ≠
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (setOpt tree bits opt) query) safe input =
      meaning (lookup? tree query) baseSafe input := by
  rw [lookup?_apply safe (setOpt_safe treeS bitsS optS) queryS,
    setOpt_apply _ treeS bitsS optS, lookup?_apply baseSafe treeS queryS]
  exact lookupRev_setOptRev_ne _ _ _ _ (fun revEq => different (List.reverse_inj.mp revEq))

/-- Looking up the key just inserted returns `inr` of the inserted value. -/
@[trust_claim] theorem lookup_insert_same {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)} {val : Val context τ}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ) (valS : Safe val Measure.Set.univ)
    (safe : Safe (lookup? (insert tree bits val) query) Measure.Set.univ :=
      lookup?_safe (insert_safe treeS bitsS valS) queryS)
    (input : (environment context).Carrier)
    (same : FirstOrder.List.decode (meaning query queryS input) =
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (insert tree bits val) query) safe input =
      .inr (meaning val valS input) :=
  (lookup_setOpt_same treeS bitsS queryS (Safe.inr valS) safe input same).trans
    (inr_apply _ _ valS input)

/-- Looking up a key distinct from the inserted key leaves its lookup unchanged. -/
@[trust_claim] theorem lookup_insert_ne {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)} {val : Val context τ}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ) (valS : Safe val Measure.Set.univ)
    (safe : Safe (lookup? (insert tree bits val) query) Measure.Set.univ :=
      lookup?_safe (insert_safe treeS bitsS valS) queryS)
    (baseSafe : Safe (lookup? tree query) Measure.Set.univ := lookup?_safe treeS queryS)
    (input : (environment context).Carrier)
    (different : FirstOrder.List.decode (meaning query queryS input) ≠
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (insert tree bits val) query) safe input =
      meaning (lookup? tree query) baseSafe input :=
  lookup_setOpt_ne treeS bitsS queryS (Safe.inr valS) safe baseSafe input different

/-- Looking up an erased key returns `inl ()`. -/
@[trust_claim] theorem lookup_erase_same {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ)
    (safe : Safe (lookup? (erase tree bits) query) Measure.Set.univ :=
      lookup?_safe (erase_safe treeS bitsS) queryS)
    (input : (environment context).Carrier)
    (same : FirstOrder.List.decode (meaning query queryS input) =
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (erase tree bits) query) safe input = .inl () :=
  (lookup_setOpt_same treeS bitsS queryS (Safe.inl Safe.unit) safe input same).trans
    ((inl_apply _ _ Safe.unit input).trans (congrArg Sum.inl (unit_apply _ input)))

/-- Erasing a key leaves every distinct key's lookup unchanged. -/
@[trust_claim] theorem lookup_erase_ne {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ)
    (safe : Safe (lookup? (erase tree bits) query) Measure.Set.univ :=
      lookup?_safe (erase_safe treeS bitsS) queryS)
    (baseSafe : Safe (lookup? tree query) Measure.Set.univ := lookup?_safe treeS queryS)
    (input : (environment context).Carrier)
    (different : FirstOrder.List.decode (meaning query queryS input) ≠
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (erase tree bits) query) safe input =
      meaning (lookup? tree query) baseSafe input :=
  lookup_setOpt_ne treeS bitsS queryS (Safe.inl Safe.unit) safe baseSafe input different

private theorem descendRev_leaf :
    ∀ (rev : List Bool) (tree : (space (RadixMap τ)).Carrier)
      (frames : List (space (Frame τ)).Carrier),
      herePoint (descendRev rev tree frames).1 = lookupRev rev tree
  | [], _, _ => rfl
  | _ :: rest, _tree, _frames => descendRev_leaf rest _ _

@[trust_claim] theorem modify_apply {tree : Val context (RadixMap τ)}
    {bits : Val context (.list .bool)} {step : Val (τ :: context) τ}
    (safe : Safe (modify tree bits step) Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (stepS : Safe step Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (modify tree bits step) safe input =
      setOptHost (meaning tree treeS input)
        (FirstOrder.List.decode (meaning bits bitsS input))
        (match lookupHost (meaning tree treeS input)
            (FirstOrder.List.decode (meaning bits bitsS input)) with
        | .inl () => .inl ()
        | .inr old => .inr (meaning step stepS (old, input))) := by
  let dCtx := .product (RadixMap τ) (.list (Frame τ)) :: context
  let optArm : Val dCtx (.sum .unit τ) :=
    .valueSumCases (hereVal (.projectFirst (.var .head)))
      (.inl .unit)
      (.inr (step.rename (Renaming.lift (Renaming.weaken _))))
  have optArmS : Safe optArm Measure.Set.univ :=
    Safe.valueSumCases (hereVal_safe (Safe.projectFirst (Safe.var _)))
      (Safe.inl Safe.unit) (Safe.inr (Safe.rename _ _ stepS))
  have bodyS : Safe
      (rebuildVal
        (mkBranchVal optArm
          (leftVal (.projectFirst (.var .head)))
          (rightVal (.projectFirst (.var .head))))
        (.projectSecond (.var .head)) : Val dCtx (RadixMap τ))
      Measure.Set.univ :=
    rebuildVal_safe
      (mkBranchVal_safe optArmS
        (leftVal_safe (Safe.projectFirst (Safe.var _)))
        (rightVal_safe (Safe.projectFirst (Safe.var _))))
      (Safe.projectSecond (Safe.var _))
  refine (app_apply _ _ safe (Safe.lam bodyS) (descendVal_safe treeS bitsS) input).trans ?_
  rw [lam_apply _ (Safe.lam bodyS) bodyS,
    descendVal_apply _ treeS bitsS,
    rebuildVal_apply bodyS
      (mkBranchVal_safe optArmS
        (leftVal_safe (Safe.projectFirst (Safe.var _)))
        (rightVal_safe (Safe.projectFirst (Safe.var _))))
      (Safe.projectSecond (Safe.var _)),
    mkBranchVal_apply _ optArmS
      (leftVal_safe (Safe.projectFirst (Safe.var _)))
      (rightVal_safe (Safe.projectFirst (Safe.var _))),
    leftVal_apply _ (Safe.projectFirst (Safe.var _)),
    rightVal_apply _ (Safe.projectFirst (Safe.var _)),
    projectFirst_apply _ _ (Safe.var _),
    projectSecond_apply _ _ (Safe.var _),
    var_apply, lookup_head, FirstOrder.List.decode_encode]
  let rev := (FirstOrder.List.decode (meaning bits bitsS input)).reverse
  let d := descendRev rev (meaning tree treeS input) []
  let dPair : (space (.product (RadixMap τ) (.list (Frame τ)))).Carrier :=
    (d.1, FirstOrder.List.encode d.2)
  let optTarget : (space (.sum .unit τ)).Carrier :=
    match lookupHost (meaning tree treeS input)
        (FirstOrder.List.decode (meaning bits bitsS input)) with
    | .inl () => .inl ()
    | .inr old => .inr (meaning step stepS (old, input))
  have optEval : meaning optArm optArmS (dPair, input) = optTarget := by
    refine (valueSumCases_apply _ _ _ optArmS (hereVal_safe (Safe.projectFirst (Safe.var _)))
        (Safe.inl Safe.unit) (Safe.inr (Safe.rename _ _ stepS)) _).trans ?_
    rw [Space.Operations.sumCases_apply, hereVal_apply _ (Safe.projectFirst (Safe.var _)),
      projectFirst_apply _ _ (Safe.var _), var_apply, lookup_head]
    dsimp only [dPair, optTarget]
    rw [descendRev_leaf]
    unfold lookupHost
    cases lookupRev rev (meaning tree treeS input) with
    | inl u =>
        cases u
        exact (inl_apply _ _ Safe.unit _).trans (congrArg Sum.inl (unit_apply _ _))
    | inr old =>
        refine (inr_apply _ _ (Safe.rename _ _ stepS) _).trans (congrArg Sum.inr ?_)
        exact rename_at step stepS (Renaming.lift (Renaming.weaken _)) (Safe.rename _ _ stepS)
          (old, dPair, input) (old, input)
          (fun bound => by cases bound <;> rfl)
  change List.foldr rebuildFramePoint
      (mkBranchPoint (meaning optArm optArmS (dPair, input)) (leftPoint d.1) (rightPoint d.1))
      d.2.reverse =
    setOptHost (meaning tree treeS input)
      (FirstOrder.List.decode (meaning bits bitsS input)) optTarget
  rw [optEval]
  exact descendRev_rebuild rev (meaning tree treeS input) [] optTarget

/-- Modifying a key maps `step` over its present value (or keeps `inl ()` if absent). -/
@[trust_claim] theorem lookup_modify_same {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)} {step : Val (τ :: context) τ}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ) (stepS : Safe step Measure.Set.univ)
    (safe : Safe (lookup? (modify tree bits step) query) Measure.Set.univ :=
      lookup?_safe (modify_safe treeS bitsS stepS) queryS)
    (baseSafe : Safe (lookup? tree query) Measure.Set.univ := lookup?_safe treeS queryS)
    (input : (environment context).Carrier)
    (same : FirstOrder.List.decode (meaning query queryS input) =
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (modify tree bits step) query) safe input =
      match meaning (lookup? tree query) baseSafe input with
      | .inl () => .inl ()
      | .inr old => .inr (meaning step stepS (old, input)) := by
  rw [lookup?_apply safe (modify_safe treeS bitsS stepS) queryS,
    modify_apply _ treeS bitsS stepS, lookup?_apply baseSafe treeS queryS, same]
  exact lookupRev_setOptRev_same _ _ _

/-- Modifying a key leaves every distinct key's lookup unchanged. -/
@[trust_claim] theorem lookup_modify_ne {tree : Val context (RadixMap τ)}
    {bits query : Val context (.list .bool)} {step : Val (τ :: context) τ}
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (queryS : Safe query Measure.Set.univ) (stepS : Safe step Measure.Set.univ)
    (safe : Safe (lookup? (modify tree bits step) query) Measure.Set.univ :=
      lookup?_safe (modify_safe treeS bitsS stepS) queryS)
    (baseSafe : Safe (lookup? tree query) Measure.Set.univ := lookup?_safe treeS queryS)
    (input : (environment context).Carrier)
    (different : FirstOrder.List.decode (meaning query queryS input) ≠
      FirstOrder.List.decode (meaning bits bitsS input)) :
    meaning (lookup? (modify tree bits step) query) safe input =
      meaning (lookup? tree query) baseSafe input := by
  rw [lookup?_apply safe (modify_safe treeS bitsS stepS) queryS,
    modify_apply _ treeS bitsS stepS, lookup?_apply baseSafe treeS queryS]
  exact lookupRev_setOptRev_ne _ _ _ _ (fun revEq => different (List.reverse_inj.mp revEq))

@[trust_claim] theorem getAndUpdate_apply {fallback : Val context τ}
    {tree : Val context (RadixMap τ)} {bits : Val context (.list .bool)}
    {step : Val (τ :: context) τ}
    (safe : Safe (getAndUpdate fallback tree bits step) Measure.Set.univ)
    (fallbackS : Safe fallback Measure.Set.univ)
    (treeS : Safe tree Measure.Set.univ) (bitsS : Safe bits Measure.Set.univ)
    (stepS : Safe step Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (getAndUpdate fallback tree bits step) safe input =
      ((match lookupHost (meaning tree treeS input)
            (FirstOrder.List.decode (meaning bits bitsS input)) with
          | .inl () => meaning fallback fallbackS input
          | .inr old => old),
        setOptHost (meaning tree treeS input)
          (FirstOrder.List.decode (meaning bits bitsS input))
          (.inr (meaning step stepS
            ((match lookupHost (meaning tree treeS input)
                  (FirstOrder.List.decode (meaning bits bitsS input)) with
                | .inl () => meaning fallback fallbackS input
                | .inr old => old), input)))) := by
  let dCtx := .product (RadixMap τ) (.list (Frame τ)) :: context
  let pCtx := τ :: dCtx
  have rebuildS : Safe
      (rebuildVal
        (mkBranchVal
          (.inr (step.rename (Renaming.lift (Renaming.weaken _))))
          (leftVal (.projectFirst (.var (.tail .head))))
          (rightVal (.projectFirst (.var (.tail .head)))))
        (.projectSecond (.var (.tail .head))) : Val pCtx (RadixMap τ))
      Measure.Set.univ :=
    rebuildVal_safe
      (mkBranchVal_safe
        (Safe.inr (Safe.rename _ _ stepS))
        (leftVal_safe (Safe.projectFirst (Safe.var _)))
        (rightVal_safe (Safe.projectFirst (Safe.var _))))
      (Safe.projectSecond (Safe.var _))
  have innerBodyS : Safe
      (Phrase.pair (.var .head)
        (rebuildVal
          (mkBranchVal
            (.inr (step.rename (Renaming.lift (Renaming.weaken _))))
            (leftVal (.projectFirst (.var (.tail .head))))
            (rightVal (.projectFirst (.var (.tail .head)))))
          (.projectSecond (.var (.tail .head)))) :
        Val pCtx (.product τ (RadixMap τ)))
      Measure.Set.univ :=
    Safe.pair (Safe.var _) rebuildS
  have prevArgS : Safe
      (Phrase.valueSumCases (hereVal (.projectFirst (.var .head)))
        ((fallback.weaken _).weaken .unit)
        (.var .head) : Val dCtx τ)
      Measure.Set.univ :=
    Safe.valueSumCases (hereVal_safe (Safe.projectFirst (Safe.var _)))
      (Safe.rename _ _ (Safe.rename _ _ fallbackS)) (Safe.var _)
  have outerBodyS := Safe.app (Safe.lam innerBodyS) prevArgS
  refine (app_apply _ _ safe (Safe.lam outerBodyS) (descendVal_safe treeS bitsS) input).trans ?_
  rw [lam_apply _ (Safe.lam outerBodyS) outerBodyS,
    descendVal_apply _ treeS bitsS]
  let rev := (FirstOrder.List.decode (meaning bits bitsS input)).reverse
  let d := descendRev rev (meaning tree treeS input) []
  let dPair : (space (.product (RadixMap τ) (.list (Frame τ)))).Carrier :=
    (d.1, FirstOrder.List.encode d.2)
  let prev : (space τ).Carrier :=
    match lookupHost (meaning tree treeS input)
        (FirstOrder.List.decode (meaning bits bitsS input)) with
    | .inl () => meaning fallback fallbackS input
    | .inr old => old
  have prevEval : meaning _ prevArgS (dPair, input) = prev := by
    refine (valueSumCases_apply _ _ _ prevArgS (hereVal_safe (Safe.projectFirst (Safe.var _)))
        (Safe.rename _ _ (Safe.rename _ _ fallbackS)) (Safe.var _) _).trans ?_
    rw [Space.Operations.sumCases_apply, hereVal_apply _ (Safe.projectFirst (Safe.var _)),
      projectFirst_apply _ _ (Safe.var _), var_apply, lookup_head]
    dsimp only [dPair, prev]
    rw [descendRev_leaf]
    unfold lookupHost
    cases lookupRev rev (meaning tree treeS input) with
    | inl u =>
        cases u
        refine (rename_at _ (Safe.rename _ _ fallbackS) (Renaming.weaken .unit)
          (Safe.rename _ _ (Safe.rename _ _ fallbackS)) _ _ (fun _ => rfl)).trans ?_
        exact rename_at fallback fallbackS (Renaming.weaken _) (Safe.rename _ _ fallbackS)
          _ input (fun _ => rfl)
    | inr old =>
        dsimp only
        rw [var_apply]
        rfl
  let optNew : (space (.sum .unit τ)).Carrier := .inr (meaning step stepS (prev, input))
  have inrEval : meaning
      (Phrase.inr (step.rename (Renaming.lift (Renaming.weaken _))) : Val pCtx (.sum .unit τ))
      (Safe.inr (Safe.rename _ _ stepS)) (prev, dPair, input) = optNew := by
    refine (inr_apply _ _ (Safe.rename _ _ stepS) _).trans (congrArg Sum.inr ?_)
    exact rename_at step stepS (Renaming.lift (Renaming.weaken _)) (Safe.rename _ _ stepS)
      (prev, dPair, input) (prev, input)
      (fun bound => by cases bound <;> rfl)
  change meaning (Phrase.app (.lam _) _) outerBodyS (dPair, input) =
    (prev, setOptHost (meaning tree treeS input)
      (FirstOrder.List.decode (meaning bits bitsS input)) optNew)
  rw [app_apply _ _ outerBodyS (Safe.lam innerBodyS) prevArgS,
    lam_apply _ (Safe.lam innerBodyS) innerBodyS, prevEval,
    pair_apply _ _ innerBodyS (Safe.var _) rebuildS,
    var_apply,
    rebuildVal_apply rebuildS
      (mkBranchVal_safe
        (Safe.inr (Safe.rename _ _ stepS))
        (leftVal_safe (Safe.projectFirst (Safe.var _)))
        (rightVal_safe (Safe.projectFirst (Safe.var _))))
      (Safe.projectSecond (Safe.var _)),
    mkBranchVal_apply _
      (Safe.inr (Safe.rename _ _ stepS))
      (leftVal_safe (Safe.projectFirst (Safe.var _)))
      (rightVal_safe (Safe.projectFirst (Safe.var _))),
    inrEval,
    leftVal_apply _ (Safe.projectFirst (Safe.var _)),
    rightVal_apply _ (Safe.projectFirst (Safe.var _)),
    projectFirst_apply _ _ (Safe.var _),
    projectSecond_apply _ _ (Safe.var _),
    var_apply]
  repeat rw [lookup_tail]
  repeat rw [lookup_head]
  dsimp only [dPair]
  rw [FirstOrder.List.decode_encode]
  exact congrArg (Prod.mk prev) (descendRev_rebuild rev (meaning tree treeS input) [] optNew)

end Bridge

end Laws

end RadixMap

end RePPL.Ch.Data
