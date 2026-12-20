module
import RePPL.Ch.Surface
meta import Trust.Claim

public import RePPL.Distributions.Stick.Replay
public import RePPL.Ch.Meaning.Memo.Cache

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.CanonicalSource

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Fold.Laws RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel

attribute [local implicit_reducible] Probability.QuasiBorel.Space.list

variable {context : Ctx}

private theorem weaken_safe {element : Ty} {value : Val context element} (bound : Ty)
    (safe : Safe value Measure.Set.univ) : Safe (value.weaken bound) Measure.Set.univ :=
  Safe.rename value (Renaming.weaken bound) safe

private theorem weaken_apply {element : Ty} (value : Val context element)
    (safe : Safe value Measure.Set.univ) (input : (environment context).Carrier) {bound : Ty}
    (point : (space bound).Carrier) :
    meaning (value.weaken bound) (weaken_safe bound safe) (point, input) =
      meaning value safe input :=
  rename_at value safe (Renaming.weaken bound) (weaken_safe bound safe) (point, input) input
    (fun _ => rfl)

private theorem foldKey_safe (state : Ty) {key : Val context .nat}
    (safe : Safe key Measure.Set.univ) :
    Safe (ch% other, rest ⊢ key : Val (state :: .nat :: context) .nat) Measure.Set.univ :=
  Safe.rename key (Renaming.skip state (Renaming.weaken .nat)) safe

private theorem foldKey_apply {state : Ty} (key : Val context .nat)
    (safe : Safe key Measure.Set.univ) (input : (environment context).Carrier)
    (other : Nat) (rest : (space state).Carrier) :
    meaning _ (foldKey_safe state safe) (rest, other, input) = meaning key safe input :=
  rename_at key safe (Renaming.skip state (Renaming.weaken .nat)) _ _ _ (fun _ => rfl)

@[implicit_reducible] def without (key : Val context .nat) (keys : Val context (.list .nat)) :
    Val context (.list .nat) :=
  ch% foldr (fun other rest => if other == key then rest else other :: rest) [] keys

@[trust_claim] theorem without_safe {key : Val context .nat} {keys : Val context (.list .nat)}
    (keySafe : Safe key Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ) :
    Safe (without key keys) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.ite
      (Safe.binary _ (Safe.var _) (foldKey_safe _ keySafe)) (Safe.var _)
      (Safe.listCons (Safe.var _) (Safe.var _)))))
    Safe.listNil keysSafe

@[trust_claim] theorem without_apply (key : Val context .nat) (keys : Val context (.list .nat))
    (keySafe : Safe key Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (without key keys) (without_safe keySafe keysSafe) input =
      FirstOrder.List.encode (element := .nat)
        ((FirstOrder.List.decode (meaning keys keysSafe input)).filter
          (fun other : Nat => decide (other ≠ meaning key keySafe input))) := by
  let cell : Val (.list .nat :: .nat :: context) (.list .nat) :=
    ch% other, rest ⊢ if other == key then rest else other :: rest
  have cellSafe : Safe cell Measure.Set.univ := Safe.ite
    (Safe.binary _ (Safe.var _) (foldKey_safe _ keySafe)) (Safe.var _)
    (Safe.listCons (Safe.var _) (Safe.var _))
  refine (listFold_apply _ _ _ (without_safe keySafe keysSafe) (Safe.lam (Safe.lam cellSafe))
      Safe.listNil keysSafe input).trans
    ?_
  have step (other : Nat) (rest : (space (.list .nat)).Carrier) : meaning (.lam (.lam cell))
        (Safe.lam (Safe.lam cellSafe)) input other rest =
      if other = meaning key keySafe input then rest
      else FirstOrder.List.encode (element := .nat) (other :: FirstOrder.List.decode rest) := by
    rw [lam_apply _ _ (Safe.lam cellSafe), lam_apply _ _ cellSafe]
    rw [ite_apply _ _ _ cellSafe
        (Safe.binary _ (Safe.var _) (foldKey_safe _ keySafe)) (Safe.var _)
        (Safe.listCons (Safe.var _) (Safe.var _)),
      binary_apply _ _ _ _ (Safe.var _) (foldKey_safe _ keySafe), var_apply,
      listCons_apply _ _ _ (Safe.var _) (Safe.var _), var_apply, var_apply]
    rw [foldKey_apply (state := .list .nat) key keySafe input other rest]
    dsimp only [lookup, Space.first, Space.second, Hom.comp, binaryValue, Space.Atoms.natEq,
      Space.Atoms.natAdd]
    change cond (Nat.beq other (meaning key keySafe input)) rest (FirstOrder.List.encode (element := .nat) (other :: FirstOrder.List.decode rest)) = _
    cases equal : Nat.beq other (meaning key keySafe input) with
    | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false equal)]; rfl
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true equal)]; rfl
  rw [listNil_apply]
  generalize FirstOrder.List.decode (meaning keys keysSafe input) = values
  induction values with
  | nil => rfl
  | cons other values ih =>
      change meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) input other
        (List.foldr _ (FirstOrder.List.encode (element := .nat) []) values) = _
      rw [step, ih, List.filter_cons]
      simp only [decide_eq_true_eq]
      by_cases same : other = meaning key keySafe input
      · rw [ite_eq_left same, ite_eq_right (not_not_intro same)]
      · rw [ite_eq_right same, ite_eq_left same, FirstOrder.List.decode_encode]

@[implicit_reducible] def firstUse (keys : Val context (.list .nat)) : Val context (.list .nat) :=
  ch% foldr (fun key rest => key :: without key rest) [] keys

@[trust_claim] theorem firstUse_safe {keys : Val context (.list .nat)}
    (keysSafe : Safe keys Measure.Set.univ) : Safe (firstUse keys) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.listCons (Safe.var _) (without_safe (Safe.var _) (Safe.var _)))))
    Safe.listNil keysSafe

@[trust_claim] theorem firstUse_apply (keys : Val context (.list .nat))
    (keysSafe : Safe keys Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (firstUse keys) (firstUse_safe keysSafe) input =
      FirstOrder.List.encode (element := .nat)
        (Measure.Exchangeable.PitmanYor.firstUse
          (FirstOrder.List.decode (meaning keys keysSafe input))) := by
  have cellSafe : Safe
      (.listCons (.var (.tail .head)) (without (.var (.tail .head)) (.var .head)) : Val
        (.list .nat :: .nat :: context) (.list .nat))
      Measure.Set.univ := Safe.listCons (Safe.var _) (without_safe (Safe.var _) (Safe.var _))
  refine (listFold_apply _ _ _ (firstUse_safe keysSafe) (Safe.lam (Safe.lam cellSafe)) Safe.listNil
      keysSafe input).trans
    ?_
  rw [listNil_apply]
  generalize FirstOrder.List.decode (meaning keys keysSafe input) = values
  induction values with
  | nil => rfl
  | cons key values ih =>
      rw [List.foldr_cons, lam_apply _ _ (Safe.lam cellSafe), lam_apply _ _ cellSafe,
        listCons_apply _ _ cellSafe (Safe.var _) (without_safe (Safe.var _) (Safe.var _)),
        var_apply, without_apply _ _ (Safe.var _) (Safe.var _), var_apply, var_apply, ih,
        FirstOrder.List.decode_encode]
      simp only [lookup, Hom.comp_apply, Space.first, Space.second, Hom.apply, FirstOrder.List.decode_encode]
      rfl

@[implicit_reducible] def indexOf (key : Val context .nat) (keys : Val context (.list .nat)) :
    Val context .nat := ch% foldr (fun other rest => if other == key then 0 else rest + 1) 0 keys

@[trust_claim] theorem indexOf_safe {key : Val context .nat} {keys : Val context (.list .nat)}
    (keySafe : Safe key Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ) :
    Safe (indexOf key keys) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.ite
      (Safe.binary _ (Safe.var _) (foldKey_safe _ keySafe)) (Safe.nat _)
      (Safe.binary _ (Safe.var _) (Safe.nat _)))))
    (Safe.nat _) keysSafe

@[trust_claim] theorem indexOf_apply (key : Val context .nat) (keys : Val context (.list .nat))
    (keySafe : Safe key Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (indexOf key keys) (indexOf_safe keySafe keysSafe) input =
      List.idxOf (α := Nat) (meaning key keySafe input)
        (FirstOrder.List.decode (meaning keys keysSafe input)) := by
  let cell : Val (.nat :: .nat :: context) .nat :=
    ch% other, rest ⊢ if other == key then 0 else rest + 1
  have cellSafe : Safe cell Measure.Set.univ := Safe.ite
    (Safe.binary _ (Safe.var _) (foldKey_safe _ keySafe)) (Safe.nat _)
    (Safe.binary _ (Safe.var _) (Safe.nat _))
  refine (listFold_apply _ _ _ (indexOf_safe keySafe keysSafe) (Safe.lam (Safe.lam cellSafe))
      (Safe.nat _) keysSafe input).trans
    ?_
  have step (other rest : Nat) : meaning (.lam (.lam cell)) (Safe.lam (Safe.lam cellSafe)) input
        other rest = if other = meaning key keySafe input then 0 else rest + 1 := by
    rw [lam_apply _ _ (Safe.lam cellSafe), lam_apply _ _ cellSafe,
      ite_apply _ _ _ cellSafe (Safe.binary _ (Safe.var _) (foldKey_safe _ keySafe))
        (Safe.nat _) (Safe.binary _ (Safe.var _) (Safe.nat _)),
      binary_apply _ _ _ _ (Safe.var _) (foldKey_safe _ keySafe), var_apply,
      nat_apply, binary_apply _ _ _ _ (Safe.var _) (Safe.nat _), var_apply, nat_apply]
    rw [foldKey_apply (state := .nat) key keySafe input other rest]
    dsimp only [lookup, Space.first, Space.second, Hom.comp, binaryValue, Space.Atoms.natEq,
      Space.Atoms.natAdd]
    change cond (Nat.beq other (meaning key keySafe input)) 0 (rest + 1) = _
    cases equal : Nat.beq other (meaning key keySafe input) with
    | false => rw [ite_eq_right (Nat.ne_of_beq_eq_false equal)]; rfl
    | true => rw [ite_eq_left (Nat.eq_of_beq_eq_true equal)]; rfl
  rw [nat_apply]
  generalize FirstOrder.List.decode (meaning keys keysSafe input) = values
  induction values with
  | nil => rfl
  | cons other values ih =>
      rw [List.foldr_cons, step, ih, List.idxOf_cons]
      simp only [beq_iff_eq]

@[implicit_reducible] def labels (firstKeys keys : Val context (.list .nat)) :
    Val context (.list .nat) := ch% FirstOrder.Fold.map (fun key => indexOf key firstKeys) keys

@[trust_claim] theorem labels_safe {firstKeys keys : Val context (.list .nat)}
    (firstSafe : Safe firstKeys Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ) :
    Safe (labels firstKeys keys) Measure.Set.univ :=
  Fold.map_safe (indexOf_safe (Safe.var _) (weaken_safe _ firstSafe)) keysSafe

@[trust_claim] theorem labels_apply (firstKeys keys : Val context (.list .nat))
    (firstSafe : Safe firstKeys Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (labels firstKeys keys) (labels_safe firstSafe keysSafe) input =
      FirstOrder.List.encode (element := .nat)
        ((FirstOrder.List.decode (meaning keys keysSafe input)).map (fun key : Nat =>
          List.idxOf key (FirstOrder.List.decode (meaning firstKeys firstSafe input)))) := by
  refine (Fold.map_apply (labels_safe firstSafe keysSafe)
      (indexOf_safe (Safe.var _) (weaken_safe _ firstSafe)) keysSafe input).trans
    ?_
  apply congrArg (FirstOrder.List.encode (element := .nat))
  apply congrArg (List.map · _)
  funext key
  rw [indexOf_apply (.var .head) (firstKeys.weaken .nat) (Safe.var _) (weaken_safe _ firstSafe),
    var_apply, weaken_apply firstKeys firstSafe input (bound := .nat) key]
  rfl

@[implicit_reducible] def canon (keys : Val context (.list .nat)) : Val context (.list .nat) :=
  ch%
    let first := firstUse keys
    labels first keys

@[trust_claim] theorem canon_safe {keys : Val context (.list .nat)}
    (keysSafe : Safe keys Measure.Set.univ) : Safe (canon keys) Measure.Set.univ :=
  Safe.app (Safe.lam (labels_safe (Safe.var _) (weaken_safe _ keysSafe))) (firstUse_safe keysSafe)

@[trust_claim] theorem canon_apply (keys : Val context (.list .nat))
    (keysSafe : Safe keys Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (canon keys) (canon_safe keysSafe) input =
      FirstOrder.List.encode (element := .nat)
        (Measure.Exchangeable.PitmanYor.canon
          (FirstOrder.List.decode (meaning keys keysSafe input))) := by
  refine (app_apply (.lam (labels (.var .head) (keys.weaken (.list .nat)))) (firstUse keys)
      (canon_safe keysSafe) (Safe.lam (labels_safe (Safe.var _) (weaken_safe _ keysSafe)))
      (firstUse_safe keysSafe) input).trans
    ?_
  rw [lam_apply _ _ (labels_safe (Safe.var _) (weaken_safe _ keysSafe)),
    labels_apply _ _ (Safe.var _) (weaken_safe _ keysSafe), var_apply,
    weaken_apply keys keysSafe input (bound := .list .nat), firstUse_apply keys keysSafe]
  simp only [lookup, Space.first, Hom.apply, FirstOrder.List.decode_encode]
  rfl

variable {element : Ty}

@[implicit_reducible] def view (table : Val context (.arrow .nat element))
    (keys : Val context (.list .nat)) : Val context (.product (.list .nat) (.list element)) :=
  ch%
    let first := firstUse keys
    (labels first keys, Replay.read table first)

@[trust_claim] theorem view_safe {table : Val context (.arrow .nat element)}
    {keys : Val context (.list .nat)} (tableSafe : Safe table Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) : Safe (view table keys) Measure.Set.univ :=
  Safe.app
    (Safe.lam (Safe.pair (labels_safe (Safe.var _) (weaken_safe _ keysSafe))
      (Replay.read_safe (weaken_safe _ tableSafe) (Safe.var _))))
    (firstUse_safe keysSafe)

@[trust_claim] theorem view_apply (table : Val context (.arrow .nat element))
    (keys : Val context (.list .nat)) (tableSafe : Safe table Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (view table keys) (view_safe tableSafe keysSafe) input =
      (FirstOrder.List.encode (element := .nat)
          (Measure.Exchangeable.PitmanYor.canon
            (FirstOrder.List.decode (meaning keys keysSafe input))),
        FirstOrder.List.encode (element := element)
          (Measure.Stick.readAtoms
            (Measure.Exchangeable.PitmanYor.firstUse
              (FirstOrder.List.decode (meaning keys keysSafe input)))
            (meaning table tableSafe input))) := by
  refine (app_apply
      (.lam (.pair (labels (.var .head) (keys.weaken (.list .nat)))
        (Replay.read (table.weaken (.list .nat)) (.var .head))))
      (firstUse keys) (view_safe tableSafe keysSafe)
      (Safe.lam (Safe.pair (labels_safe (Safe.var _) (weaken_safe _ keysSafe))
        (Replay.read_safe (weaken_safe _ tableSafe) (Safe.var _))))
      (firstUse_safe keysSafe) input).trans
    ?_
  rw [lam_apply _ _
      (Safe.pair (labels_safe (Safe.var _) (weaken_safe _ keysSafe))
        (Replay.read_safe (weaken_safe _ tableSafe) (Safe.var _))),
    pair_apply _ _ _ (labels_safe (Safe.var _) (weaken_safe _ keysSafe))
      (Replay.read_safe (weaken_safe _ tableSafe) (Safe.var _)),
    labels_apply _ _ (Safe.var _) (weaken_safe _ keysSafe),
    Replay.read_apply _ _ (weaken_safe _ tableSafe) (Safe.var _), var_apply,
    weaken_apply keys keysSafe input (bound := .list .nat),
    weaken_apply table tableSafe input (bound := .list .nat), firstUse_apply keys keysSafe]
  simp only [lookup, Space.first, Hom.apply, FirstOrder.List.decode_encode]
  rfl

@[trust_claim] theorem read_firstUse_apply (table : Val context (.arrow .nat element))
    (keys : Val context (.list .nat)) (tableSafe : Safe table Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (Replay.read table (firstUse keys))
        (Replay.read_safe tableSafe (firstUse_safe keysSafe)) input =
      FirstOrder.List.encode (element := element)
        (Measure.Stick.readAtoms
          (Measure.Exchangeable.PitmanYor.firstUse
            (FirstOrder.List.decode (meaning keys keysSafe input)))
          (meaning table tableSafe input)) := by
  rw [Replay.read_apply _ _ tableSafe (firstUse_safe keysSafe), firstUse_apply,
    FirstOrder.List.decode_encode]

@[trust_claim] theorem replay_apply (table : Val context (.arrow .nat element))
    (keys : Val context (.list .nat)) (tableSafe : Safe table Measure.Set.univ)
    (keysSafe : Safe keys Measure.Set.univ) (input : (environment context).Carrier)
    (fallback : (space element).Carrier) :
    Measure.Stick.replayAtoms
        (FirstOrder.List.decode (meaning (canon keys) (canon_safe keysSafe) input)) fallback
        (FirstOrder.List.decode (meaning (Replay.read table (firstUse keys))
          (Replay.read_safe tableSafe (firstUse_safe keysSafe)) input)) =
      FirstOrder.List.decode
        (meaning (Replay.read table keys) (Replay.read_safe tableSafe keysSafe) input) := by
  rw [canon_apply, read_firstUse_apply, Replay.read_apply _ _ tableSafe keysSafe,
    FirstOrder.List.decode_encode, FirstOrder.List.decode_encode, FirstOrder.List.decode_encode]
  exact Measure.Stick.replay_firstUse _ _ _

end RePPL.Distributions.Stick.CanonicalSource
