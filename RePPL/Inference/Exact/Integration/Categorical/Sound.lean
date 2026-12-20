module

public import RePPL.Inference.Exact.Integration.Categorical
public import RePPL.Distributions.Categorical.Law
public import RePPL.Inference.Exact.Integration.Sound
meta import Trust.Claim

@[expose] public section

/-! # The categorical block is sound

The code beneath the weights draws the categorical law of the weights at the
head of the environment (`beneath_law`). Its block is the expectation block of
that same code, so the code is related to the block on every region
(`tail_related`), and the registered blocks are sound (`blocksSound`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Integration.Categorical.Sound

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open RePPL.Distributions.Categorical
open RePPL.Inference.Exact.Integration.Sound (block_related blockCode_safe meaning_lift_weaken RelatedOn)

variable {context : Ctx}

theorem tailCode_safe {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)} (tail : RePPL.Distributions.Categorical.Code.Tail body) :
    Safe (tailCode tail) Measure.Set.univ := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  exact blockCode_safe (law := @RePPL.Distributions.Categorical.Code.beneath count nonzero _) Law.drawn_safe (Safe.var _)

theorem meaning_of_eq {judgment : Judgment} {left right : Phrase context judgment}
    (same : left = right) (leftSafe : Safe left Measure.Set.univ)
    (rightSafe : Safe right Measure.Set.univ) :
    meaning left leftSafe = meaning right rightSafe := by
  subst same
  rfl

/-- The code beneath its weights draws the categorical law of the weights at
the head of the environment. -/
theorem beneath_law {count : Nat} [NeZero count]
    (safe : Safe (RePPL.Distributions.Categorical.Code.beneath (count := count) (context := context)) Measure.Set.univ)
    (weights : (space (.tensor [count] (.real .nonneg))).Carrier)
    (rest : (environment context).Carrier) :
    meaning RePPL.Distributions.Categorical.Code.beneath safe (weights, rest) = categoricalValue count weights := by
  have whole : Safe
      (RePPL.Distributions.Categorical.Code.code count (.var .head : Val (.tensor [count] (.real .nonneg) :: context) _))
      Measure.Set.univ := Law.code_safe (Safe.var _)
  have renamed : Safe
      ((RePPL.Distributions.Categorical.Code.beneath (count := count) (context := context)).rename
        (Renaming.lift (Renaming.weaken (.tensor [count] (.real .nonneg)))))
      Measure.Set.univ := Safe.rename _ _ safe
  have lifted := meaning_lift_weaken (bound := .tensor [count] (.real .nonneg)) RePPL.Distributions.Categorical.Code.beneath safe
    renamed weights weights rest
  rw [meaning_of_eq (RePPL.Distributions.Categorical.Code.beneath_rename (Renaming.weaken _)) renamed Law.drawn_safe] at lifted
  have opened := bind_ret_apply (.var .head) (RePPL.Distributions.Categorical.Code.beneath (count := count)) whole (Safe.var _)
    Law.drawn_safe (weights, rest)
  have law := Law.code_law (.var .head) (Safe.var _) whole (weights, rest)
  rw [var_apply] at opened law
  exact lifted.symm.trans (opened.symm.trans law)

/-- The code beneath its weights is related to its block on every region,
through its global meaning. -/
theorem tail_related {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)} (tail : RePPL.Distributions.Categorical.Code.Tail body)
    (target : Safe (tailCode tail) Measure.Set.univ) (region : Region (bound :: context))
    (safe : Safe body region) :
    RelatedOn region (meaningOn body region safe) (meaning (tailCode tail) target) := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  obtain rfl := eq_of_heq same
  intro point image environment
  rw [meaningOn_eq_meaning _ Law.drawn_safe safe point]
  exact block_related (context := .tensor [count] (.real .nonneg) :: context) RePPL.Distributions.Categorical.Code.beneath
    (Phrase.var Var.head) Law.drawn_safe (Safe.var _) target (Hom.identity (space (.index [count])))
    (fun _ => rfl) (fun _ _ _ => var_apply _ _ _) image
    ((beneath_law _ point.val.1 point.val.2).trans
      ((congrArg (categoricalValue count) (Hom.ext environment.1)).trans
        (beneath_law _ image.1 image.2).symm))

/-- Wherever the categorical block reads a body, its code is safe and related
to the body on every region where the body is safe. -/
@[trust_claim] theorem integrationBlock_related : integrationBlock.Related :=
  ⟨fun found => by
      change Option.map tailCode (RePPL.Distributions.Categorical.Code.tail? _) = some _ at found
      obtain ⟨tail, _, rfl⟩ := Option.map_eq_some_iff.mp found
      exact tailCode_safe tail, fun found target region safe => by
        change Option.map tailCode (RePPL.Distributions.Categorical.Code.tail? _) = some _ at found
        obtain ⟨tail, _, rfl⟩ := Option.map_eq_some_iff.mp found
        exact tail_related tail target region safe⟩

theorem blocksSound : @Integration.Block.Blocks.Sound blocks :=
  Integration.Block.Blocks.Sound.singleton integrationBlock_related

end RePPL.Inference.Exact.Integration.Categorical.Sound
