module

public import RePPL.Ch.Data.RadixKey
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.RadixMap.View

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Rules

variable {key value : Ty} {ctx : Ctx}

structure Index (key value : Ty) (ctx : Ctx) where
  encoding : RadixKey.KeyEncoding key
  tree : Val ctx (RadixMap value)
  safe : Safe tree Measure.Set.univ

def empty (enc : RadixKey.KeyEncoding key) : Index key value ctx :=
  ⟨enc, emptyVal, emptyVal_safe⟩

def Index.read (index : Index key value ctx) (atKey : Val ctx key) :
    Val ctx (.sum .unit value) :=
  lookup? index.tree (index.encoding.encode atKey)

def Index.write (index : Index key value ctx)
    (atKey : Val ctx key) (entry : Val ctx (.sum .unit value))
    (ks : Safe (index.encoding.encode atKey) Measure.Set.univ)
    (vs : Safe entry Measure.Set.univ) : Index key value ctx :=
  ⟨index.encoding, setOpt index.tree (index.encoding.encode atKey) entry,
    setOpt_safe index.safe ks vs⟩

abbrev Relation (key value : Ty) :=
  (space key).Carrier → (space (.sum .unit value)).Carrier

noncomputable def assign (source : Relation key value) (k : (space key).Carrier)
    (v : (space (.sum .unit value)).Carrier) : Relation key value := by
  classical
  exact fun q => if q = k then v else source q

variable {input : (environment ctx).Carrier} {domain : (space key).Carrier → Prop}
  {bits : (space key).Carrier → List Bool}

def Represents (index : Index key value ctx) (domain : (space key).Carrier → Prop)
    (input : (environment ctx).Carrier) (source : Relation key value) : Prop :=
  ∀ (q : Val ctx key) (qs : Safe q Measure.Set.univ)
    (rs : Safe (index.read q) Measure.Set.univ), domain (meaning q qs input) →
      meaning (index.read q) rs input = source (meaning q qs input)

@[trust_claim] theorem empty_represents {enc : RadixKey.KeyEncoding key}
    (ready : enc.Ready bits) (input : (environment ctx).Carrier) :
    Represents (empty (value := value) enc) domain input (fun _ => .inl ()) := by
  intro q qs rs _
  exact lookup_empty (ready.safe qs) rs input

@[trust_claim] theorem Represents.write {index : Index key value ctx} {source : Relation key value}
    (h : Represents index domain input source) (sound : index.encoding.SoundOn domain bits)
    (k : Val ctx key) (v : Val ctx (.sum .unit value))
    (ks : Safe k Measure.Set.univ) (vs : Safe v Measure.Set.univ)
    (ok : domain (meaning k ks input)) :
    Represents (index.write k v (sound.safe ks) vs) domain input
      (assign source (meaning k ks input) (meaning v vs input)) := by
  classical
  intro q qs rs reached
  unfold assign
  split
  next same =>
    apply lookup_setOpt_same index.safe (sound.safe ks) (sound.safe qs) vs rs input
    rw [sound.apply q qs, sound.apply k ks, same]
  next different =>
    refine (lookup_setOpt_ne index.safe (sound.safe ks) (sound.safe qs) vs rs
      (lookup?_safe index.safe (sound.safe qs)) input ?_).trans (h q qs _ reached)
    rw [sound.apply q qs, sound.apply k ks]
    exact fun eq => different (sound.injective _ _ reached ok eq)

@[trust_claim] theorem Represents.replace {index : Index key value ctx} {source : Relation key value}
    (h : Represents index domain input source) (ready : index.encoding.Ready bits)
    (q : Val ctx key) (qs : Safe q Measure.Set.univ) (ok : domain (meaning q qs input))
    (original : Val ctx (.sum .unit value)) (os : Safe original Measure.Set.univ)
    (reads : meaning original os input = source (meaning q qs input)) :
    meaning (index.read q) (lookup?_safe index.safe (ready.safe qs)) input =
      meaning original os input :=
  (h q qs _ ok).trans reads.symm

abbrev Change (key value : Ty) := Ty.product key (.sum .unit value)

variable {enc : RadixKey.KeyEncoding key}

def applyChange (enc : RadixKey.KeyEncoding key) :
    Val (RadixMap value :: Change key value :: ctx) (RadixMap value) :=
  ch% change, tree ⊢ setOpt tree (enc.encode change.1) change.2

@[trust_claim] theorem applyChange_safe (ready : enc.Ready bits) :
    Safe (applyChange (value := value) (ctx := ctx) enc) Measure.Set.univ :=
  setOpt_safe (Safe.var _) (ready.safe (Safe.projectFirst (Safe.var _)))
    (Safe.projectSecond (Safe.var _))

def materialize (ready : enc.Ready bits) (history : Val ctx (.list (Change key value)))
    (hs : Safe history Measure.Set.univ) : Index key value ctx :=
  ⟨enc, ch% foldr (fun change tree => applyChange enc) emptyVal history,
    Safe.listFold (Safe.lam (Safe.lam (applyChange_safe ready))) emptyVal_safe hs⟩

noncomputable def latest (records : List (space (Change key value)).Carrier) :
    Relation key value :=
  records.foldr (fun pair rest => assign rest pair.1 pair.2) (fun _ => .inl ())

@[trust_claim] theorem materialize_represents
    (sound : enc.SoundOn domain bits) (history : Val ctx (.list (Change key value)))
    (hs : Safe history Measure.Set.univ)
    (within : ∀ pair ∈ FirstOrder.List.decode (meaning history hs input), domain pair.1) :
    Represents (materialize sound.toReady history hs) domain input
      (latest (FirstOrder.List.decode (meaning history hs input))) := by
  classical
  intro q qs rs reached
  have body := applyChange_safe (ctx := ctx) (value := value) sound.toReady
  have base := (emptyVal_safe (context := ctx) (τ := value))
  change Safe (lookup? (.listFold (.lam (.lam (applyChange enc))) emptyVal history)
    (enc.encode q)) Measure.Set.univ at rs
  change meaning (lookup? (.listFold (.lam (.lam (applyChange enc))) emptyVal history)
    (enc.encode q)) rs input = _
  rw [lookup?_apply rs (Safe.listFold (Safe.lam (Safe.lam body)) base hs) (sound.safe qs),
    listFold_apply _ _ _ _ (Safe.lam (Safe.lam body)) base hs, emptyVal_apply,
    sound.apply q qs, lookupHost]
  generalize FirstOrder.List.decode (meaning history hs input) = records at *
  induction records with
  | nil =>
    rw [List.foldr_nil, lookupRev_empty]
    rfl
  | cons pair rest ih =>
    have valid := within pair (by simp)
    have tail := ih (fun x mem => within x (List.mem_cons_of_mem _ mem))
    rw [List.foldr_cons, lam_apply _ (Safe.lam (Safe.lam body)) (Safe.lam body),
      lam_apply _ (Safe.lam body) body]
    unfold applyChange at body ⊢
    rw [setOpt_apply body (Safe.var _) (sound.safe (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _)), sound.apply _ (Safe.projectFirst (Safe.var _)),
      projectFirst_apply _ _ (Safe.var _), projectSecond_apply _ _ (Safe.var _),
      var_apply, var_apply, lookup_tail, lookup_head, lookup_head, setOptHost]
    change _ = assign (latest rest) pair.1 pair.2 (meaning q qs input)
    unfold assign
    split
    next eq => rw [eq, lookupRev_setOptRev_same]
    next different =>
      rw [lookupRev_setOptRev_ne]
      · exact tail
      · intro eq
        apply different
        apply sound.injective _ _ reached valid
        simpa only [List.reverse_reverse] using congrArg List.reverse eq

abbrev Cell (value : Ty) := Ty.sum .unit value
abbrev ScanContext (value : Ty) (ctx : Ctx) := Cell value :: Change .nat value :: .nat :: ctx

def scanCell : Val (ScanContext value ctx) (Cell value) :=
  ch% key, change, held ⊢ if key == change.1 then change.2 else held

@[trust_claim] theorem scanCell_safe : Safe (scanCell (value := value) (ctx := ctx)) Measure.Set.univ :=
  Safe.ite (Safe.binary _ (Safe.var _) (Safe.projectFirst (Safe.var _)))
    (Safe.projectSecond (Safe.var _)) (Safe.var _)

def scan (history : Val (.nat :: ctx) (.list (Change .nat value))) :
    Val (.nat :: ctx) (Cell value) := ch% foldr (fun change held => scanCell) none history

@[trust_claim] theorem scan_safe {history : Val (.nat :: ctx) (.list (Change .nat value))}
    (hs : Safe history Measure.Set.univ) : Safe (scan history) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam scanCell_safe)) (Safe.inl Safe.unit) hs

@[trust_claim] theorem scan_latest {history : Val (.nat :: ctx) (.list (Change .nat value))}
    (hs : Safe history Measure.Set.univ) (q : Nat) (env : (environment ctx).Carrier) :
    meaning (scan history) (scan_safe hs) (q, env) =
      latest (FirstOrder.List.decode (meaning history hs (q, env))) q := by
  classical
  have cell := scanCell_safe (ctx := ctx) (value := value)
  refine (listFold_apply _ _ _ (scan_safe hs) (Safe.lam (Safe.lam cell))
    (Safe.inl Safe.unit) hs (q, env)).trans ?_
  generalize FirstOrder.List.decode (meaning history hs (q, env)) = entries
  induction entries with
  | nil =>
    rw [List.foldr_nil, inl_apply _ _ Safe.unit, unit_apply]
    rfl
  | cons pair rest ih =>
    rw [List.foldr_cons, lam_apply _ (Safe.lam (Safe.lam cell)) (Safe.lam cell),
      lam_apply _ (Safe.lam cell) cell]
    unfold scanCell at cell ⊢
    rw [ite_apply _ _ _ cell (Safe.binary _ (Safe.var _) (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _)) (Safe.var _),
      binary_apply _ _ _ _ (Safe.var _) (Safe.projectFirst (Safe.var _)),
      projectFirst_apply _ _ (Safe.var _), projectSecond_apply _ _ (Safe.var _),
      var_apply, var_apply, var_apply]
    change cond (q == (pair.1 : Nat)) pair.2 _ = assign (latest rest) pair.1 pair.2 q
    unfold assign
    by_cases h : q = pair.1
    · rw [ite_eq_left h, h, beq_self_eq_true, Bool.cond_true]
    · rw [ite_eq_right h, beq_eq_false_iff_ne.mpr h, Bool.cond_false]
      exact ih

@[trust_claim] theorem indexed_scan
    {enc : RadixKey.KeyEncoding .nat} {domain : Nat → Prop} {path : Nat → List Bool}
    (sound : enc.SoundOn domain path)
    (history : Val (.nat :: ctx) (.list (Change .nat value))) (hs : Safe history Measure.Set.univ)
    (q : Nat) (env : (environment ctx).Carrier) (ok : domain q)
    (within : ∀ pair ∈ FirstOrder.List.decode (meaning history hs (q, env)), domain pair.1) :
    let index := materialize sound.toReady history hs
    meaning (index.read (.var .head)) (lookup?_safe index.safe (sound.safe (Safe.var _))) (q, env) =
      meaning (scan history) (scan_safe hs) (q, env) := by
  apply (materialize_represents sound history hs within).replace sound.toReady
    (.var .head) (Safe.var _) _ (scan history) (scan_safe hs)
  · rw [scan_latest hs q env, var_apply, lookup_head]
  · rw [var_apply, lookup_head]
    exact ok

end RePPL.Ch.Data.RadixMap.View
