module
import RePPL.Ch.Meaning.Reads.Tactic

public import RePPL.Inference.MCMC.Auxiliary.Ball

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Auxiliary.Ball.Hamming

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Probability.Real Probability.Measure
open RePPL.Distributions.Categorical.Runtime.Code (total Weights)
open RePPL.Inference.MCMC.Auxiliary.Pairs RePPL.Inference.MCMC.Auxiliary.Ball
open RePPL.Inference.MCMC.Auxiliary.Pick

def strings (symbols : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | sites + 1 => (strings symbols sites).flatMap fun rest => (List.range symbols).map (· :: rest)

def hamming (sites : Nat) (first second : List Nat) : Nat :=
  (List.range sites).foldr (fun position count =>
    match Nat.beq (first.getD position 0) (second.getD position 0) with
    | true => count
    | false => count + 1) 0

def listedLists {Δ : Ctx} : List (List Nat) → Val Δ (.list (.list .nat))
  | [] => ch% ([] : List (List ℕ))
  | item :: rest =>
      let head : Val Δ (.list .nat) := listed item
      let tail := listedLists rest
      ch% head :: tail

theorem listedLists_reads {Δ : Ctx} (region : RePPL.Ch.Meaning.Safe.Region Δ) (codes : List (List Nat)) :
    ∃ reading, RePPL.Ch.Meaning.Reads (listedLists (Δ := Δ) codes) region reading ∧
      ∀ point, RePPL.Ch.Meaning.FirstOrder.List.decode (reading point) =
        codes.map (RePPL.Ch.Meaning.FirstOrder.List.encode (element := .nat)) := by
  induction codes with
  | nil => exact ⟨_, RePPL.Ch.Meaning.Reads.listNil region, fun _ => RePPL.Ch.Meaning.FirstOrder.List.decode_encode _⟩
  | cons item rest tailFacts =>
      obtain ⟨tail, tailReads, tailValue⟩ := tailFacts
      obtain ⟨element, elementReads, elementValue⟩ := listed_reads region item
      refine ⟨_, RePPL.Ch.Meaning.Reads.listCons elementReads tailReads, fun point => ?_⟩
      erw [RePPL.Ch.Meaning.Safe.List.decode_consValue, tailValue]
      refine congrArg (· :: _) ?_
      rw [← elementValue point, RePPL.Ch.Meaning.FirstOrder.List.encode_decode]

theorem listedLists_safe {Δ : Ctx} (codes : List (List Nat)) :
    Meaning.Safe (listedLists (Δ := Δ) codes) Probability.Measure.Set.univ :=
  (listedLists_reads Probability.Measure.Set.univ codes).elim fun _ facts => facts.1.safe

theorem listedLists_meaning {Δ : Ctx} (codes : List (List Nat))
    (safe : Meaning.Safe (listedLists (Δ := Δ) codes) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment Δ).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning (listedLists codes) safe input) =
      codes.map (RePPL.Ch.Meaning.FirstOrder.List.encode (element := .nat)) := by
  obtain ⟨reading, reads, value⟩ := listedLists_reads (Δ := Δ) Probability.Measure.Set.univ codes
  rw [meaning_reads reads safe]
  exact value _

def distance {Δ : Ctx} (sites : Nat) (first second : Val Δ (.list .nat)) : Val Δ .nat :=
  let positions : Val Δ (.list .nat) := listed (List.range sites)
  let left : Val (.nat :: .nat :: Δ) .nat :=
    elementAt ((first.weaken .nat).weaken .nat) (.var (.tail .head)) (.literal .nat 0)
  let right : Val (.nat :: .nat :: Δ) .nat :=
    elementAt ((second.weaken .nat).weaken .nat) (.var (.tail .head)) (.literal .nat 0)
  ch% foldr (fun (position : ℕ) => fun (count : ℕ) => if left == right then count else count + 1)
    0 positions

section Distance

variable {Δ : Ctx} {first second : Val Δ (.list .nat)}

theorem part_safe (list : Val Δ (.list .nat)) (listSafe : Meaning.Safe list Probability.Measure.Set.univ) :
    Meaning.Safe (elementAt (Δ := .nat :: .nat :: Δ) ((list.weaken .nat).weaken .nat)
      (.var (.tail .head)) (.literal .nat 0)) Probability.Measure.Set.univ :=
  elementAt_safe (Meaning.Safe.rename _ _ (Meaning.Safe.rename _ _ listSafe)) (Meaning.Safe.var _)
    (Meaning.Safe.of_pure rfl _)

theorem part_meaning (list : Val Δ (.list .nat)) (listSafe : Meaning.Safe list Probability.Measure.Set.univ)
    (safe : Meaning.Safe (elementAt (Δ := .nat :: .nat :: Δ) ((list.weaken .nat).weaken .nat)
      (.var (.tail .head)) (.literal .nat 0)) Probability.Measure.Set.univ)
    (count position : Nat) (input : (RePPL.Ch.Meaning.Space.Types.environment Δ).Carrier) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning _ safe (count, position, input) =
      (RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)).getD position (0 : Nat) := by
  have onceSafe : Meaning.Safe (list.weaken .nat) Probability.Measure.Set.univ := Meaning.Safe.rename _ _ listSafe
  rw [elementAt_meaning (list := (list.weaken .nat).weaken .nat) (Meaning.Safe.rename _ _ onceSafe)
      (Meaning.Safe.var _)
      (Meaning.Safe.of_pure rfl _) safe,
    RePPL.Ch.Meaning.Safe.Meaning.weaken _ onceSafe, RePPL.Ch.Meaning.Safe.Meaning.weaken _ listSafe,
    RePPL.Ch.Meaning.Safe.Values.var_apply, RePPL.Ch.Meaning.Safe.Rules.literal_apply]
  rfl

attribute [local irreducible] elementAt in
theorem distance_reads (sites : Nat) (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ) :
    ∃ reading, RePPL.Ch.Meaning.Reads (distance sites first second) Probability.Measure.Set.univ reading := by
  obtain ⟨positions, positionsReads, _⟩ := listed_reads (Δ := Δ) Probability.Measure.Set.univ (List.range sites)
  have leftSafe := part_safe first firstSafe
  have rightSafe := part_safe second secondSafe
  apply Exists.intro
  unfold distance
  reads
  · exact RePPL.Ch.Meaning.Reads.of_safe_everywhere _ leftSafe _
  · exact RePPL.Ch.Meaning.Reads.of_safe_everywhere _ rightSafe _

theorem distance_safe (sites : Nat) (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ) : Meaning.Safe (distance sites first second) Probability.Measure.Set.univ :=
  safe_of_reads (distance_reads sites firstSafe secondSafe)

attribute [local irreducible] elementAt in
theorem distance_meaning (sites : Nat) (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ) (safe : Meaning.Safe (distance sites first second) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment Δ).Carrier) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning (distance sites first second) safe input =
      hamming sites (RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning first firstSafe input))
        (RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning second secondSafe input)) := by
  obtain ⟨positions, positionsReads, positionsValue⟩ := listed_reads (Δ := Δ) Probability.Measure.Set.univ (List.range sites)
  have leftSafe := part_safe first firstSafe
  have rightSafe := part_safe second secondSafe
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold distance
    reads
    · exact RePPL.Ch.Meaning.Reads.of_safe_everywhere _ leftSafe _
    · exact RePPL.Ch.Meaning.Reads.of_safe_everywhere _ rightSafe _
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_comp_apply, positionsValue]
  unfold hamming
  refine congrArg (fun step => List.foldr step _ _) (funext fun position => funext fun count => ?_)
  read_point
  all_goals
    rename_i condition
    erw [part_meaning first firstSafe, part_meaning second secondSafe] at condition
  · rw [show Nat.beq _ _ = true from condition]
  · rw [show Nat.beq _ _ = false from Bool.eq_false_iff.mpr condition]

end Distance

def ball {context : Ctx} (codes : List (List Nat)) (sites radius : Nat) :
    Val (.list .nat :: context) (.list (.list .nat)) :=
  let candidates : Val (.list .nat :: context) (.list (.list .nat)) := listedLists codes
  let far : Val (.list (.list .nat) :: .list .nat :: .list .nat :: context) .bool :=
    .binary .natLt (.literal .nat radius)
      (distance sites (.var (.tail (.tail .head))) (.var (.tail .head)))
  ch% x ⊢ foldr (fun (y : List ℕ) => fun (rest : List (List ℕ)) =>
      if far then rest else y :: rest) [] candidates

noncomputable def close (sites radius : Nat)
    (point item : (RePPL.Ch.Meaning.Space.Types.space (.list .nat)).Carrier) : Bool :=
  !(Nat.blt radius (hamming sites (RePPL.Ch.Meaning.FirstOrder.List.decode point)
    (RePPL.Ch.Meaning.FirstOrder.List.decode item)))

attribute [local irreducible] distance in
theorem ball_meaning {context : Ctx} (codes : List (List Nat)) (sites radius : Nat)
    (safe : Meaning.Safe (ball (context := context) codes sites radius) Probability.Measure.Set.univ)
    (point : (RePPL.Ch.Meaning.Space.Types.space (.list .nat)).Carrier)
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning (ball codes sites radius) safe (point, input)) =
      (codes.map (RePPL.Ch.Meaning.FirstOrder.List.encode (element := .nat))).filter (close sites radius point) := by
  obtain ⟨candidates, candidatesReads, candidatesValue⟩ :=
    listedLists_reads (Δ := .list .nat :: context) Probability.Measure.Set.univ codes
  have measuredSafe := distance_safe (Δ := .list (.list .nat) :: .list .nat :: .list .nat :: context)
    sites (first := .var (.tail (.tail .head))) (second := .var (.tail .head))
    (Meaning.Safe.var _) (Meaning.Safe.var _)
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold ball
    reads
    exact RePPL.Ch.Meaning.Reads.of_safe_everywhere _ measuredSafe _
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_comp_apply, candidatesValue]
  rw [filter_foldr (element := .list .nat) (close sites radius point) _ _ ?starts ?steps]
  case starts => exact RePPL.Ch.Meaning.FirstOrder.List.decode_encode _
  case steps =>
    intro item rest
    read_point
    all_goals
      rename_i condition
      erw [distance_meaning sites (Meaning.Safe.var _) (Meaning.Safe.var _), RePPL.Ch.Meaning.Safe.Values.var_apply, RePPL.Ch.Meaning.Safe.Values.var_apply] at condition
    · have closed : close sites radius point item = false := by
        unfold close
        have decided : Nat.blt radius (hamming sites (RePPL.Ch.Meaning.FirstOrder.List.decode point) (RePPL.Ch.Meaning.FirstOrder.List.decode item)) = true :=
          condition
        rw [decided]
        rfl
      rw [closed]
      rfl
    · have closed : close sites radius point item = true := by
        unfold close
        have decided : Nat.blt radius (hamming sites (RePPL.Ch.Meaning.FirstOrder.List.decode point) (RePPL.Ch.Meaning.FirstOrder.List.decode item)) = false :=
          Bool.eq_false_iff.mpr condition
        rw [decided]
        rfl
      rw [closed]
      rfl

attribute [local irreducible] distance in
theorem ball_safe {context : Ctx} (codes : List (List Nat)) (sites radius : Nat) :
    Meaning.Safe (ball (context := context) codes sites radius) Probability.Measure.Set.univ := by
  obtain ⟨candidates, candidatesReads, _⟩ :=
    listedLists_reads (Δ := .list .nat :: context) Probability.Measure.Set.univ codes
  have measuredSafe := distance_safe (Δ := .list (.list .nat) :: .list .nat :: .list .nat :: context)
    sites (first := .var (.tail (.tail .head))) (second := .var (.tail .head))
    (Meaning.Safe.var _) (Meaning.Safe.var _)
  refine safe_of_reads ?_
  apply Exists.intro
  unfold ball
  reads
  exact RePPL.Ch.Meaning.Reads.of_safe_everywhere _ measuredSafe _

theorem hamming_swap (sites : Nat) (first second : List Nat) :
    hamming sites first second = hamming sites second first := by
  unfold hamming
  refine congrArg (fun step => List.foldr step 0 (List.range sites)) (funext fun position => ?_)
  rw [show Nat.beq (first.getD position 0) (second.getD position 0) =
      Nat.beq (second.getD position 0) (first.getD position 0) from by
    rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, eq_comm]]

theorem hamming_self (sites : Nat) (point : List Nat) : hamming sites point point = 0 := by
  unfold hamming
  induction List.range sites with
  | nil => rfl
  | cons position rest induction => rw [List.foldr_cons, induction, Nat.beq_refl]

theorem close_swap (sites radius : Nat) (point item : (RePPL.Ch.Meaning.Space.Types.space (.list .nat)).Carrier) :
    close sites radius point item = close sites radius item point := by
  unfold close
  rw [hamming_swap]

theorem close_self (sites radius : Nat) (point : (RePPL.Ch.Meaning.Space.Types.space (.list .nat)).Carrier) :
    close sites radius point point = true := by
  unfold close
  rw [hamming_self]
  rfl

theorem encoded_nodup (codes : List (List Nat)) (nodup : codes.Nodup) :
    (codes.map (RePPL.Ch.Meaning.FirstOrder.List.encode (element := .nat))).Nodup :=
  List.Pairwise.map _ (fun first second differ same => differ (by
    have decoded := congrArg (RePPL.Ch.Meaning.FirstOrder.List.decode (element := .nat)) same
    rwa [RePPL.Ch.Meaning.FirstOrder.List.decode_encode, RePPL.Ch.Meaning.FirstOrder.List.decode_encode] at decoded)) nodup

end RePPL.Inference.MCMC.Auxiliary.Ball.Hamming
