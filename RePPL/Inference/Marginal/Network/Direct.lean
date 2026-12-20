module
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

public import RePPL.Inference.Marginal.Network.Newest
public import RePPL.Inference.Marginal.Network.Fit
public import RePPL.Inference.Marginal.Frame.Unread
public import RePPL.Inference.Marginal.Frame.Absorb
public import RePPL.Inference.Marginal.Frame.Loop
public import RePPL.Inference.Marginal.Frame.Return
public import RePPL.Inference.Marginal.Frame.Leaves
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Ch.Syntax.Binding.Call
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# Direct kernel steps for linear-Gaussian networks

Single-step kernel theorems for the Gaussian network builder (`networkStart`,
`networkLetAlias`, `networkGrow`, `networkAbsorb`, `networkPrune`,
`networkReturnInto`, `networkReturnFinal`, `networkLoop`) plus linear `O(d)`
list unpacking via `popReal`.

Every step emits already-spelled `Phrase.call` residual code directly without
intermediate `.unit` bindings, `Cells.pack`/`unpack`, `settle_frame`, or
kernel `rfl` reduction of `Reads.subst` / `Phrase.subst` / `renameOption`.
-/

namespace RePPL.Inference.Marginal.Network.Direct

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Absorb
open RePPL.Inference.Marginal.Frame.Extend
open RePPL.Inference.Marginal.Frame.Forward (Stepped)
open RePPL.Inference.Marginal.Linear (RowAt)
open RePPL.Inference.Marginal.Network
open RePPL.Ch.Meaning.Space.Append (joinOf frontOf_joinOf backOf_joinOf lookup_inFront)
open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode
  eval_listCases eval_nilValue)
open Surface.Derived
open RePPL.Distributions.Functions.List (reals entry_eq_headD rat_zero)
open RePPL.Distributions.GaussianVector.Network (RowTy)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier)
open RePPL.Distributions.GaussianVector.Update (ObservationTy)
open RePPL.Inference.Marginal.Distributions.GaussianVector (Nodes Rows nodesDraw nodesDraw_safe
  growRows growRows_safe dropRows dropRows_safe rowsUpdate rowsUpdate_safe
  rowsUpdate_fst_eq rowsUpdate_snd_eq growDraw growDraw_safe networkCell
  rowLikelihood rowLikelihood_safe
  fitTo ruler ruler_pure spare spare_pure fitted fitted_safe fitOf fitOf_safe meaning_fitOf
  fitAt length_fitAt rowsOf frontOf frontOf_safe frontGiven frontGiven_safe meaning_frontGiven
  fitDraws fitDraws_law growFit growFit_flips growFit_extendAt fitCell fitCell_absorbs
  fitRowsUpdate fitRowsUpdate_safe fitRowsUpdate_fst_eq fitRowsUpdate_snd_eq
  seenGiven seenGiven_safe seenGiven_agrees
  newestFit newestFit_safe dropAt dropGiven onto onto_safe)
open _root_.RePPL.Distributions.Prelude.Normal (normal normal_safe)
open _root_.RePPL.Distributions.Normal.Likelihood (normalDensity)
open RePPL.Inference.Marginal.Frame.Call (call₂ call₃)
open RePPL.Inference.Marginal.Frame.Reading (images₂ images₃ meaning_call₂ meaning_call₃)
open Probability.Analysis.Gaussian (entry)
open Probability.Measure.Real (Carrier)

section PopUnpack

/-- Split the head real (default `0`) and tail list (default `[]`) in one match. -/
ch def popReal (values : List ℝ) ⊢ ℝ × List ℝ :=
  match values with
  | [] => (0, [])
  | value :: rest => (value, rest)

theorem popReal_pure : Pure popReal := rfl

theorem popReal_safe : Safe popReal Measure.Set.univ :=
  Safe.of_pure popReal_pure _

private theorem popReal_eval_aux (pure : Pure popReal) (values : Nodes.denote base) :
    (popReal.eval base pure (values, ())).1.val = entry (reals values) 0 ∧
      reals (popReal.eval base pure (values, ())).2 = (reals values).drop 1 := by
  revert pure
  unfold popReal
  intro pure
  simp only [phrase_eval, eval_listCases, Declared.Term.Arms.denote, Ty.share, Var.get,
    LiteralForm.denote, eval_nilValue]
  unfold reals
  cases denoteDecode base (.real .all) values with
  | nil =>
      simp only [List.map_nil, List.drop_nil, denoteDecode_encode]
      exact ⟨rat_zero, trivial⟩
  | cons head tail =>
      simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, denoteDecode_encode]
      exact ⟨rfl, trivial⟩

theorem popReal_eval (values : Nodes.denote base) :
    (popReal.eval base popReal_pure (values, ())).1.val = entry (reals values) 0 ∧
      reals (popReal.eval base popReal_pure (values, ())).2 = (reals values).drop 1 :=
  popReal_eval_aux popReal_pure values

theorem popReal_apply (safe : Safe popReal Measure.Set.univ) (nodes : (space Nodes).Carrier) :
    (Safe.Meaning.meaning popReal safe (nodes, ())).1.val =
        entry (reals (Space.Comparison.toAtomic listCarrier nodes)) 0 ∧
      reals (Space.Comparison.toAtomic listCarrier (Safe.Meaning.meaning popReal safe (nodes, ())).2) =
        (reals (Space.Comparison.toAtomic listCarrier nodes)).drop 1 := by
  have hAtom := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons (context := []) listCarrier True.intro)
    (Syntax.FirstOrder.product (.real .all) listCarrier) popReal popReal_pure safe (nodes, ())
  have hEval := popReal_eval (Space.Comparison.toAtomic listCarrier nodes)
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun p => p.1.val) hAtom
    exact h1.trans hEval.1
  · have h2 := congrArg (fun p => reals p.2) hAtom
    exact h2.trans hEval.2

abbrev PopTy : Ty := .product (.real .all) Nodes

def popCtx : Nat → Ctx → Ctx
  | 0, c => c
  | k + 1, c => popCtx k (PopTy :: c)

def shiftPopVar {A : Ty} : (k : Nat) → {c : Ctx} → Var c A → Var (popCtx k c) A
  | 0, _, v => v
  | k + 1, _, v => shiftPopVar k (.tail v)

def popVarAt : {c : Ctx} → (total index : Nat) → index < total → Var (popCtx total c) PopTy
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | c, total + 1, 0, _ => shiftPopVar total (c := PopTy :: c) .head
  | c, total + 1, index + 1, h => popVarAt (c := PopTy :: c) total index (Nat.lt_of_succ_lt_succ h)

def popCall {c : Ctx} (src : Val c Nodes) : Val c PopTy :=
  Phrase.call popReal (Assignment.cons src Assignment.nil)

theorem popCall_safe {c : Ctx} {src : Val c Nodes} (srcSafe : Safe src Measure.Set.univ) :
    Safe (popCall src) Measure.Set.univ :=
  Safe.subst _ _ (fun | .head => srcSafe) popReal_safe

theorem popCall_meaning {c : Ctx} {src : Val c Nodes}
    (srcSafe : Safe src Measure.Set.univ) (safe : Safe (popCall src) Measure.Set.univ)
    (env : (environment c).Carrier) :
    Safe.Meaning.meaning (popCall src) safe env =
      Safe.Meaning.meaning popReal popReal_safe (Safe.Meaning.meaning src srcSafe env, ()) :=
  Safe.Meaning.subst_at popReal popReal_safe (Assignment.cons src Assignment.nil).substitution
    (fun | .head => srcSafe) safe env (Safe.Meaning.meaning src srcSafe env, ()) fun
    | .head => rfl

def popChain {c : Ctx} {R : Ty} : (k : Nat) → Val c Nodes → Val (popCtx k c) R → Val c R
  | 0, _, body => body
  | k + 1, src, body =>
      Phrase.app (Phrase.lam (popChain k (.projectSecond (.var .head)) body)) (popCall src)

theorem popChain_safe {c : Ctx} {R : Ty} : (k : Nat) → {src : Val c Nodes} →
    {body : Val (popCtx k c) R} →
    Safe src Measure.Set.univ → Safe body Measure.Set.univ →
    Safe (popChain k src body) Measure.Set.univ
  | 0, _, _, _, bodySafe => bodySafe
  | k + 1, _, _, srcSafe, bodySafe =>
      Safe.app (Safe.lam (popChain_safe k (Safe.projectSecond (Safe.var _)) bodySafe))
        (popCall_safe srcSafe)

noncomputable def popEnv : (k : Nat) → (space Nodes).Carrier → {c : Ctx} →
    (environment c).Carrier → (environment (popCtx k c)).Carrier
  | 0, _, _, env => env
  | k + 1, xs, _, env =>
      let p := Safe.Meaning.meaning popReal popReal_safe (xs, ())
      popEnv k p.2 (p, env)

theorem popChain_meaning {c : Ctx} {R : Ty} : (k : Nat) → {src : Val c Nodes} →
    {body : Val (popCtx k c) R} →
    (srcSafe : Safe src Measure.Set.univ) → (bodySafe : Safe body Measure.Set.univ) →
    (safe : Safe (popChain k src body) Measure.Set.univ) →
    (env : (environment c).Carrier) →
    Safe.Meaning.meaning (popChain k src body) safe env =
      Safe.Meaning.meaning body bodySafe (popEnv k (Safe.Meaning.meaning src srcSafe env) env)
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, src, body, srcSafe, bodySafe, safe, env => by
      have lamSafe : Safe (Phrase.lam (popChain k (.projectSecond (.var .head)) body)) Measure.Set.univ :=
        Safe.lam (popChain_safe k (Safe.projectSecond (Safe.var _)) bodySafe)
      have argSafe : Safe (popCall src) Measure.Set.univ := popCall_safe srcSafe
      dsimp only [popChain] at safe ⊢
      rw [Safe.Values.app_apply _ _ safe lamSafe argSafe env,
        Safe.Values.lam_apply _ lamSafe (popChain_safe k (Safe.projectSecond (Safe.var _)) bodySafe) env,
        popCall_meaning srcSafe argSafe env,
        popChain_meaning k (Safe.projectSecond (Safe.var _)) bodySafe _ _]
      congr 1
      have hSnd : Safe.Meaning.meaning (.projectSecond (.var .head) : Val (PopTy :: c) Nodes)
          (Safe.projectSecond (Safe.var _)) (Safe.Meaning.meaning popReal popReal_safe
            (Safe.Meaning.meaning src srcSafe env, ()), env) =
          (Safe.Meaning.meaning popReal popReal_safe (Safe.Meaning.meaning src srcSafe env, ())).2 := by
        rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
        rfl
      rw [hSnd]
      rfl

theorem lookup_shiftPopVar {A : Ty} : (k : Nat) → {c : Ctx} → (v : Var c A) →
    (xs : (space Nodes).Carrier) → (env : (environment c).Carrier) →
    Space.Types.lookup (shiftPopVar k v) (popEnv k xs env) = Space.Types.lookup v env
  | 0, _, _, _, _ => rfl
  | k + 1, _, v, _, _ => lookup_shiftPopVar k (.tail v) _ _

theorem popEnv_entry : (total index : Nat) → (h : index < total) → {c : Ctx} →
    (xs : (space Nodes).Carrier) → (env : (environment c).Carrier) →
    (Space.Types.lookup (popVarAt (c := c) total index h) (popEnv total xs env)).1.val =
      entry (reals (Space.Comparison.toAtomic listCarrier xs)) index
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | total + 1, 0, _, c, xs, env => by
      change (Space.Types.lookup (shiftPopVar total (c := PopTy :: c) .head)
        (popEnv total (Safe.Meaning.meaning popReal popReal_safe (xs, ())).2
          (Safe.Meaning.meaning popReal popReal_safe (xs, ()), env))).1.val = _
      rw [lookup_shiftPopVar]
      exact (popReal_apply popReal_safe xs).1
  | total + 1, index + 1, h, c, xs, env => by
      change (Space.Types.lookup (popVarAt (c := PopTy :: c) total index (Nat.lt_of_succ_lt_succ h))
        (popEnv total (Safe.Meaning.meaning popReal popReal_safe (xs, ())).2
          (Safe.Meaning.meaning popReal popReal_safe (xs, ()), env))).1.val = _
      rw [popEnv_entry total index (Nat.lt_of_succ_lt_succ h) (c := PopTy :: c)
        (Safe.Meaning.meaning popReal popReal_safe (xs, ())).2
        (Safe.Meaning.meaning popReal popReal_safe (xs, ()), env),
        (popReal_apply popReal_safe xs).2, entry_drop]
      congr 1
      omega

/-- Linear `O(d)` unpack specification for a tuple of node places. -/
inductive UnpackTerm (count : Nat) : Ty → Type
  | place (index : Nat) (h : index < count) : UnpackTerm count (.real .all)
  | pair {A B : Ty} : UnpackTerm count A → UnpackTerm count B → UnpackTerm count (.product A B)

def UnpackTerm.places {count : Nat} {c : Ctx} (nodes : Var c Nodes) :
    {A : Ty} → UnpackTerm count A → Val c A
  | _, .place index _ => placeAt index nodes
  | _, .pair l r => .pair (l.places nodes) (r.places nodes)

theorem UnpackTerm.places_safe {count : Nat} {c : Ctx} (nodes : Var c Nodes) :
    {A : Ty} → (t : UnpackTerm count A) → Safe (t.places nodes) Measure.Set.univ
  | _, .place index _ => placeAt_safe index nodes
  | _, .pair l r => Safe.pair (l.places_safe nodes) (r.places_safe nodes)

def UnpackTerm.body {count : Nat} {c : Ctx} : {A : Ty} → UnpackTerm count A → Val (popCtx count c) A
  | _, .place index h => .projectFirst (.var (popVarAt count index h))
  | _, .pair l r => .pair l.body r.body

theorem UnpackTerm.body_safe {count : Nat} {c : Ctx} :
    {A : Ty} → (t : UnpackTerm count A) → Safe (t.body (c := c)) Measure.Set.univ
  | _, .place _ _ => Safe.projectFirst (Safe.var _)
  | _, .pair l r => Safe.pair l.body_safe r.body_safe

def UnpackTerm.unpack {count : Nat} {c : Ctx} (nodes : Var c Nodes) {A : Ty}
    (t : UnpackTerm count A) : Val c A :=
  popChain count (.var nodes) t.body

theorem UnpackTerm.unpack_safe {count : Nat} {c : Ctx} (nodes : Var c Nodes) {A : Ty}
    (t : UnpackTerm count A) : Safe (t.unpack nodes) Measure.Set.univ :=
  popChain_safe count (Safe.var nodes) t.body_safe

theorem UnpackTerm.body_eq_places {count : Nat} {c : Ctx} (nodes : Var c Nodes) :
    {A : Ty} → (t : UnpackTerm count A) →
    (bSafe : Safe (t.body (c := c)) Measure.Set.univ) →
    (pSafe : Safe (t.places nodes) Measure.Set.univ) →
    (env : (environment c).Carrier) →
    Safe.Meaning.meaning t.body bSafe (popEnv count (Space.Types.lookup nodes env) env) =
      Safe.Meaning.meaning (t.places nodes) pSafe env
  | _, .place index h, bSafe, pSafe, env => by
      dsimp only [UnpackTerm.body, UnpackTerm.places] at bSafe pSafe ⊢
      refine Subtype.ext ?_
      rw [Safe.Rules.projectFirst_apply _ bSafe (Safe.var _), Safe.Values.var_apply,
        popEnv_entry count index h, placeAt_apply]
  | _, .pair l r, bSafe, pSafe, env => by
      dsimp only [UnpackTerm.body, UnpackTerm.places] at bSafe pSafe ⊢
      rw [Safe.Rules.pair_apply _ _ bSafe l.body_safe r.body_safe,
        Safe.Rules.pair_apply _ _ pSafe (l.places_safe nodes) (r.places_safe nodes)]
      exact Prod.ext (l.body_eq_places nodes _ _ env) (r.body_eq_places nodes _ _ env)

theorem UnpackTerm.unpack_eq_places {count : Nat} {c : Ctx} (nodes : Var c Nodes) {A : Ty}
    (t : UnpackTerm count A) (uSafe : Safe (t.unpack nodes) Measure.Set.univ)
    (pSafe : Safe (t.places nodes) Measure.Set.univ) (env : (environment c).Carrier) :
    Safe.Meaning.meaning (t.unpack nodes) uSafe env =
      Safe.Meaning.meaning (t.places nodes) pSafe env := by
  dsimp only [UnpackTerm.unpack] at uSafe ⊢
  rw [popChain_meaning count (Safe.var nodes) t.body_safe uSafe env,
    Safe.Values.var_apply]
  exact t.body_eq_places nodes t.body_safe pSafe env

end PopUnpack

section StructuralReads

/-- Canonical single-cell Gaussian network frame. -/
noncomputable abbrev netFrame {Δ Γ : Ctx} (count : Nat) (place : Val Δ Rows)
    (reads : Reads Δ [Nodes] Γ) : Frame Δ Γ :=
  ⟨[Nodes], .cons (Cell.root (fitDraws count) place) .nil, reads⟩

/-- Structural witness of `s.var x = w`. -/
inductive SuffixAt : {Γ Δ : Ctx} → Suffix Γ Δ → {A : Ty} → Var Γ A → Var Δ A → Prop
  | refl {Γ : Ctx} {A : Ty} (x : Var Γ A) : SuffixAt .refl x x
  | cons {Γ Δ : Ctx} {B A : Ty} {s : Suffix Γ Δ} {x : Var Γ A} {w : Var Δ A} :
      SuffixAt s x w → SuffixAt (.cons (A := B) s) x (.tail w)

theorem SuffixAt.eq {Γ Δ : Ctx} {s : Suffix Γ Δ} {A : Ty} {x : Var Γ A} {w : Var Δ A}
    (h : SuffixAt s x w) : s.var x = w := by
  induction h with
  | refl _ => rfl
  | cons _ ih => exact congrArg Var.tail ih

/-- Structural witness of `reads.subst x = v`, avoiding kernel `Reads.subst` unfolding. -/
inductive ReadsAt {Δ L : Ctx} : {Γ : Ctx} → Reads Δ L Γ → {A : Ty} → Var Γ A → Val (L ++ Δ) A → Prop
  | head {A : Ty} {Γ : Ctx} (v : Val (L ++ Δ) A) (rest : Reads Δ L Γ) :
      ReadsAt (.cons v rest) .head v
  | tail {A B : Ty} {Γ : Ctx} (u : Val (L ++ Δ) B) {rest : Reads Δ L Γ}
      {x : Var Γ A} {v : Val (L ++ Δ) A} :
      ReadsAt rest x v → ReadsAt (.cons u rest) (.tail x) v
  | same {Γ : Ctx} {A : Ty} {ending : Suffix Γ Δ} {x : Var Γ A} {w : Var Δ A} :
      SuffixAt ending x w → ReadsAt (.same ending) x (.var (inBack L w))

theorem ReadsAt.eq {Δ L Γ : Ctx} {reads : Reads Δ L Γ} {A : Ty} {x : Var Γ A} {v : Val (L ++ Δ) A}
    (h : ReadsAt reads x v) : reads.subst x = v := by
  induction h with
  | head _ _ => rfl
  | tail _ _ ih => exact ih
  | same hs => exact congrArg (fun u => Phrase.var (inBack L u)) hs.eq

theorem ResidualOf.var_at {Γ Δ : Ctx} {b : Frame Δ Γ} {ty : Ty} (v : Var Γ ty) (w : Var Δ ty)
    (hAt : ReadsAt b.reads v (.var (inBack b.latents w))) :
    ResidualOf b (.var v) (.var w) :=
  ResidualOf.var v w hAt.eq

theorem rowAt_place_at {Γ Δ : Ctx} {b : Frame Δ Γ} (v : Var Γ (.real .all))
    (index : Var b.latents Nodes) (k : Nat)
    (hAt : ReadsAt b.reads v (placeAt k (Append.inFront (Δ := Δ) index))) :
    RowAt b (.var v) (.var (Append.inFront (Δ := Δ) index)) realZero (basisRow k) :=
  rowAt_place v index k hAt.eq

/-- Structural witness that `value : Val Γ A` evaluates identically to `valRead : Val (L ++ Δ) A`
under `reads`. Supports direct projections, chained tail-`let` spines, and pure residual phrases. -/
inductive ReadVal {Δ L Γ : Ctx} (reads : Reads Δ L Γ) :
    {A : Ty} → Val Γ A → Val (L ++ Δ) A → Prop where
  | var {A : Ty} {v : Var Γ A} {valRead : Val (L ++ Δ) A} :
      ReadsAt reads v valRead → ReadVal reads (.var v) valRead
  | projFst {A B : Ty} {e : Val Γ (.product A B)} {a : Val (L ++ Δ) A} {b : Val (L ++ Δ) B} :
      ReadVal reads e (.pair a b) → ReadVal reads (.projectFirst e) a
  | projSnd {A B : Ty} {e : Val Γ (.product A B)} {a : Val (L ++ Δ) A} {b : Val (L ++ Δ) B} :
      ReadVal reads e (.pair a b) → ReadVal reads (.projectSecond e) b
  | projFstVal {A B : Ty} {e : Val Γ (.product A B)} {e' : Val (L ++ Δ) (.product A B)} :
      ReadVal reads e e' → ReadVal reads (.projectFirst e) (.projectFirst e')
  | projSndVal {A B : Ty} {e : Val Γ (.product A B)} {e' : Val (L ++ Δ) (.product A B)} :
      ReadVal reads e e' → ReadVal reads (.projectSecond e) (.projectSecond e')
  | pair {A B : Ty} {a : Val Γ A} {a' : Val (L ++ Δ) A} {b : Val Γ B} {b' : Val (L ++ Δ) B} :
      ReadVal reads a a' → ReadVal reads b b' → ReadVal reads (.pair a b) (.pair a' b')
  | unit : ReadVal reads .unit .unit
  | literal {A : Ty} (form : LiteralForm .top A) (val : form.Carrier) :
      ReadVal reads (.literal form val) (.literal form val)
  | unary {A B : Ty} (op : UnaryOp A B) {e : Val Γ A} {e' : Val (L ++ Δ) A} :
      ReadVal reads e e' → ReadVal reads (.unary op e) (.unary op e')
  | binary {A B C : Ty} (op : BinaryOp A B C) {e1 : Val Γ A} {e1' : Val (L ++ Δ) A}
      {e2 : Val Γ B} {e2' : Val (L ++ Δ) B} :
      ReadVal reads e1 e1' → ReadVal reads e2 e2' →
      ReadVal reads (.binary op e1 e2) (.binary op e1' e2')

theorem ReadVal.srcSafe {Δ L Γ : Ctx} {reads : Reads Δ L Γ} {A : Ty}
    {e : Val Γ A} {e' : Val (L ++ Δ) A} (h : ReadVal reads e e') : Safe e Measure.Set.univ := by
  induction h with
  | var _ => exact Safe.var _
  | projFst _ ih => exact Safe.projectFirst ih
  | projSnd _ ih => exact Safe.projectSecond ih
  | projFstVal _ ih => exact Safe.projectFirst ih
  | projSndVal _ ih => exact Safe.projectSecond ih
  | pair _ _ ih1 ih2 => exact Safe.pair ih1 ih2
  | unit => exact Safe.unit
  | literal form val => exact Safe.literal form val
  | unary op _ ih => exact Safe.unary op ih
  | binary op _ _ ih1 ih2 => exact Safe.binary op ih1 ih2

theorem ReadVal.readSafe {Δ L Γ : Ctx} {reads : Reads Δ L Γ} {A : Ty}
    {e : Val Γ A} {e' : Val (L ++ Δ) A} (h : ReadVal reads e e') (rSafe : reads.Defined) :
    Safe e' Measure.Set.univ := by
  induction h with
  | @var _ v _ hAt =>
      have hSub := reads.allSafe rSafe v
      rw [hAt.eq] at hSub
      exact hSub
  | projFst _ ih => exact Safe.pair_first ih
  | projSnd _ ih => exact Safe.pair_second ih
  | projFstVal _ ih => exact Safe.projectFirst ih
  | projSndVal _ ih => exact Safe.projectSecond ih
  | pair _ _ ih1 ih2 => exact Safe.pair ih1 ih2
  | unit => exact Safe.unit
  | literal form val => exact Safe.literal form val
  | unary op _ ih => exact Safe.unary op ih
  | binary op _ _ ih1 ih2 => exact Safe.binary op ih1 ih2

theorem ReadVal.meaning {Δ L Γ : Ctx} {reads : Reads Δ L Γ} {A : Ty}
    {e : Val Γ A} {e' : Val (L ++ Δ) A} (h : ReadVal reads e e')
    (rSafe : reads.Defined) (sSafe : Safe e Measure.Set.univ) (eSafe : Safe e' Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning e sSafe (reads.env rSafe (latent, residual)) =
      Safe.Meaning.meaning e' eSafe (joinOf (Γ₀ := Δ) L (latent, residual)) := by
  induction h with
  | @var A v valRead hAt =>
      rw [Safe.Values.var_apply, ← reads.lookup_env rSafe latent residual v]
      exact congrArg (fun f => f (joinOf (Γ₀ := Δ) L (latent, residual)))
        (Safe.Meaning.meaning_congr (reads.allSafe rSafe v) eSafe hAt.eq)
  | @projFst A B inner a b hInner ih =>
      have pSafe := hInner.readSafe rSafe
      rw [Safe.Rules.projectFirst_apply inner sSafe hInner.srcSafe,
        ih hInner.srcSafe pSafe,
        Safe.Rules.pair_apply a b pSafe eSafe (Safe.pair_second pSafe)]
  | @projSnd A B inner a b hInner ih =>
      have pSafe := hInner.readSafe rSafe
      rw [Safe.Rules.projectSecond_apply inner sSafe hInner.srcSafe,
        ih hInner.srcSafe pSafe,
        Safe.Rules.pair_apply a b pSafe (Safe.pair_first pSafe) eSafe]
  | @projFstVal A B inner inner' hInner ih =>
      have iSafe := hInner.readSafe rSafe
      rw [Safe.Rules.projectFirst_apply inner sSafe hInner.srcSafe,
        Safe.Rules.projectFirst_apply inner' eSafe iSafe, ih hInner.srcSafe iSafe]
  | @projSndVal A B inner inner' hInner ih =>
      have iSafe := hInner.readSafe rSafe
      rw [Safe.Rules.projectSecond_apply inner sSafe hInner.srcSafe,
        Safe.Rules.projectSecond_apply inner' eSafe iSafe, ih hInner.srcSafe iSafe]
  | @pair A B a a' b b' hA hB ihA ihB =>
      have aSafe := hA.readSafe rSafe
      have bSafe := hB.readSafe rSafe
      rw [Safe.Rules.pair_apply a b sSafe hA.srcSafe hB.srcSafe,
        Safe.Rules.pair_apply a' b' eSafe aSafe bSafe,
        ihA hA.srcSafe aSafe, ihB hB.srcSafe bSafe]
  | unit =>
      rw [Safe.Rules.unit_apply, Safe.Rules.unit_apply]
  | literal form val =>
      rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]
  | @unary A B op inner inner' hInner ih =>
      have iSafe := hInner.readSafe rSafe
      rw [Safe.Values.unary_apply op inner sSafe hInner.srcSafe,
        Safe.Values.unary_apply op inner' eSafe iSafe, ih hInner.srcSafe iSafe]
  | @binary A B C op e1 e1' e2 e2' h1 h2 ih1 ih2 =>
      have s1 := h1.readSafe rSafe
      have s2 := h2.readSafe rSafe
      rw [Safe.Values.binary_apply op e1 e2 sSafe h1.srcSafe h2.srcSafe,
        Safe.Values.binary_apply op e1' e2' eSafe s1 s2,
        ih1 h1.srcSafe s1, ih2 h2.srcSafe s2]

/-- Structural preservation of a read across adding a residual binding `B`
and replacing the head `Nodes` list by a grown list whose front `count` entries match. -/
inductive KeptRead (count : Nat) (B : Ty) (Δ : Ctx) :
    {A : Ty} → Val (Nodes :: Δ) A → Val (Nodes :: B :: Δ) A → Prop where
  | place {k : Nat} (hk : k < count) :
      KeptRead count B Δ (placeAt k .head) (placeAt k .head)
  | pair {A₁ A₂ : Ty} {a : Val (Nodes :: Δ) A₁} {a' : Val (Nodes :: B :: Δ) A₁}
      {b : Val (Nodes :: Δ) A₂} {b' : Val (Nodes :: B :: Δ) A₂} :
      KeptRead count B Δ a a' → KeptRead count B Δ b b' →
      KeptRead count B Δ (.pair a b) (.pair a' b')
  | unit : KeptRead count B Δ .unit .unit
  | varBack {A : Ty} (w : Var Δ A) :
      KeptRead count B Δ (.var (.tail w)) (.var (.tail (.tail w)))
  | projFst {A₁ A₂ : Ty} {e : Val (Nodes :: Δ) (.product A₁ A₂)}
      {e' : Val (Nodes :: B :: Δ) (.product A₁ A₂)} :
      KeptRead count B Δ e e' →
      KeptRead count B Δ (.projectFirst e) (.projectFirst e')
  | projSnd {A₁ A₂ : Ty} {e : Val (Nodes :: Δ) (.product A₁ A₂)}
      {e' : Val (Nodes :: B :: Δ) (.product A₁ A₂)} :
      KeptRead count B Δ e e' →
      KeptRead count B Δ (.projectSecond e) (.projectSecond e')
  | literal {A : Ty} (form : LiteralForm .top A) (val : form.Carrier) :
      KeptRead count B Δ (.literal form val) (.literal form val)
  | unary {A₁ A₂ : Ty} (op : UnaryOp A₁ A₂) {e : Val (Nodes :: Δ) A₁} {e' : Val (Nodes :: B :: Δ) A₁} :
      KeptRead count B Δ e e' →
      KeptRead count B Δ (.unary op e) (.unary op e')
  | binary {A₁ A₂ A₃ : Ty} (op : BinaryOp A₁ A₂ A₃)
      {e1 : Val (Nodes :: Δ) A₁} {e1' : Val (Nodes :: B :: Δ) A₁}
      {e2 : Val (Nodes :: Δ) A₂} {e2' : Val (Nodes :: B :: Δ) A₂} :
      KeptRead count B Δ e1 e1' → KeptRead count B Δ e2 e2' →
      KeptRead count B Δ (.binary op e1 e2) (.binary op e1' e2')

theorem KeptRead.safe' {count : Nat} {B : Ty} {Δ : Ctx} {A : Ty}
    {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: B :: Δ) A}
    (h : KeptRead count B Δ v v') : Safe v' Measure.Set.univ := by
  induction h with
  | place _ => exact placeAt_safe _ .head
  | pair _ _ ih1 ih2 => exact Safe.pair ih1 ih2
  | unit => exact Safe.unit
  | varBack _ => exact Safe.var _
  | projFst _ ih => exact Safe.projectFirst ih
  | projSnd _ ih => exact Safe.projectSecond ih
  | literal form val => exact Safe.literal form val
  | unary op _ ih => exact Safe.unary op ih
  | binary op _ _ ih1 ih2 => exact Safe.binary op ih1 ih2

theorem KeptRead.meaning {count : Nat} {B : Ty} {Δ : Ctx} {A : Ty}
    {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: B :: Δ) A}
    (h : KeptRead count B Δ v v')
    (s : Safe v Measure.Set.univ) (s' : Safe v' Measure.Set.univ)
    (oldNodes grownNodes : (space Nodes).Carrier)
    (hTake : reals (Space.Comparison.toAtomic listCarrier oldNodes) =
      (reals (Space.Comparison.toAtomic listCarrier grownNodes)).take count)
    (carried : (space B).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning v' s' (grownNodes, (carried, residual)) =
      Safe.Meaning.meaning v s (oldNodes, residual) := by
  induction h with
  | @place k hk =>
      refine Subtype.ext ?_
      rw [placeAt_apply, placeAt_apply]
      show entry (reals (Space.Comparison.toAtomic listCarrier grownNodes)) k =
        entry (reals (Space.Comparison.toAtomic listCarrier oldNodes)) k
      rw [hTake, entry_take _ hk]
  | pair hA hB ihA ihB =>
      rw [Safe.Rules.pair_apply _ _ s' hA.safe' hB.safe',
        Safe.Rules.pair_apply _ _ s (Safe.pair_first s) (Safe.pair_second s)]
      exact Prod.ext (ihA _ _) (ihB _ _)
  | unit =>
      rw [Safe.Rules.unit_apply, Safe.Rules.unit_apply]
  | varBack w =>
      rw [Safe.Values.var_apply, Safe.Values.var_apply]
      rfl
  | projFst hE ih =>
      rw [Safe.Rules.projectFirst_apply _ s' hE.safe',
        Safe.Rules.projectFirst_apply _ s (Safe.projectFirst_child s), ih _ _]
  | projSnd hE ih =>
      rw [Safe.Rules.projectSecond_apply _ s' hE.safe',
        Safe.Rules.projectSecond_apply _ s (Safe.projectSecond_child s), ih _ _]
  | literal form val =>
      rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]
  | unary op hE ih =>
      rw [Safe.Values.unary_apply op _ s' hE.safe',
        Safe.Values.unary_apply op _ s (Safe.unary_operand s), ih _ _]
  | binary op h1 h2 ih1 ih2 =>
      rw [Safe.Values.binary_apply op _ _ s' h1.safe' h2.safe',
        Safe.Values.binary_apply op _ _ s (Safe.binary_left s) (Safe.binary_right s),
        ih1 _ _, ih2 _ _]

/-- Structural preservation of `Reads` across a `growFit count` step (`O(1)` on `.same`). -/
inductive GrownReads (count : Nat) (B : Ty) {Δ : Ctx} :
    {Γ : Ctx} → Reads Δ [Nodes] Γ → Reads (B :: Δ) [Nodes] Γ → Prop where
  | nil : GrownReads count B .nil .nil
  | same {Γ : Ctx} (ending : Suffix Γ Δ) :
      GrownReads count B (.same ending) (.same (.cons ending))
  | cons {Γ : Ctx} {A : Ty} {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: B :: Δ) A}
      {rest : Reads Δ [Nodes] Γ} {rest' : Reads (B :: Δ) [Nodes] Γ} :
      KeptRead count B Δ v v' → GrownReads count B rest rest' →
      GrownReads count B (.cons v rest) (.cons v' rest')

theorem GrownReads.defined {count : Nat} {B : Ty} {Δ Γ : Ctx}
    {reads : Reads Δ [Nodes] Γ} {reads' : Reads (B :: Δ) [Nodes] Γ}
    (h : GrownReads count B reads reads') : reads.Defined → reads'.Defined := by
  induction h with
  | nil => exact id
  | same _ => exact fun _ => trivial
  | cons hk _ ih => exact fun s => ⟨hk.safe', ih s.2⟩

theorem GrownReads.env {count : Nat} {B : Ty} {Δ Γ : Ctx}
    {reads : Reads Δ [Nodes] Γ} {reads' : Reads (B :: Δ) [Nodes] Γ}
    (h : GrownReads count B reads reads') (s : reads.Defined) (s' : reads'.Defined)
    (oldNodes grownNodes : (space Nodes).Carrier)
    (hTake : reals (Space.Comparison.toAtomic listCarrier oldNodes) =
      (reals (Space.Comparison.toAtomic listCarrier grownNodes)).take count)
    (carried : (space B).Carrier) (residual : (environment Δ).Carrier) :
    reads'.env s' ((grownNodes, ()), (carried, residual)) =
      reads.env s ((oldNodes, ()), residual) := by
  induction h with
  | nil => rfl
  | same _ => rfl
  | cons hk _ ih =>
      exact Prod.ext (hk.meaning s.1 s'.1 oldNodes grownNodes hTake carried residual) (ih s.2 s'.2)

/-- Structural weakening of a read across `k` new residual bindings (keeping `Nodes` unchanged). -/
inductive ShiftRead (Δ Δ' : Ctx) (ρ : Renaming Δ Δ') :
    {A : Ty} → Val (Nodes :: Δ) A → Val (Nodes :: Δ') A → Prop where
  | place (k : Nat) : ShiftRead Δ Δ' ρ (placeAt k .head) (placeAt k .head)
  | pair {A₁ A₂ : Ty} {a : Val (Nodes :: Δ) A₁} {a' : Val (Nodes :: Δ') A₁}
      {b : Val (Nodes :: Δ) A₂} {b' : Val (Nodes :: Δ') A₂} :
      ShiftRead Δ Δ' ρ a a' → ShiftRead Δ Δ' ρ b b' →
      ShiftRead Δ Δ' ρ (.pair a b) (.pair a' b')
  | unit : ShiftRead Δ Δ' ρ .unit .unit
  | varBack {A : Ty} (w : Var Δ A) :
      ShiftRead Δ Δ' ρ (.var (.tail w)) (.var (.tail (ρ w)))
  | projFst {A₁ A₂ : Ty} {e : Val (Nodes :: Δ) (.product A₁ A₂)}
      {e' : Val (Nodes :: Δ') (.product A₁ A₂)} :
      ShiftRead Δ Δ' ρ e e' → ShiftRead Δ Δ' ρ (.projectFirst e) (.projectFirst e')
  | projSnd {A₁ A₂ : Ty} {e : Val (Nodes :: Δ) (.product A₁ A₂)}
      {e' : Val (Nodes :: Δ') (.product A₁ A₂)} :
      ShiftRead Δ Δ' ρ e e' → ShiftRead Δ Δ' ρ (.projectSecond e) (.projectSecond e')
  | literal {A : Ty} (form : LiteralForm .top A) (val : form.Carrier) :
      ShiftRead Δ Δ' ρ (.literal form val) (.literal form val)
  | unary {A₁ A₂ : Ty} (op : UnaryOp A₁ A₂) {e : Val (Nodes :: Δ) A₁} {e' : Val (Nodes :: Δ') A₁} :
      ShiftRead Δ Δ' ρ e e' → ShiftRead Δ Δ' ρ (.unary op e) (.unary op e')
  | binary {A₁ A₂ A₃ : Ty} (op : BinaryOp A₁ A₂ A₃)
      {e1 : Val (Nodes :: Δ) A₁} {e1' : Val (Nodes :: Δ') A₁}
      {e2 : Val (Nodes :: Δ) A₂} {e2' : Val (Nodes :: Δ') A₂} :
      ShiftRead Δ Δ' ρ e1 e1' → ShiftRead Δ Δ' ρ e2 e2' →
      ShiftRead Δ Δ' ρ (.binary op e1 e2) (.binary op e1' e2')

theorem ShiftRead.safe' {Δ Δ' : Ctx} {ρ : Renaming Δ Δ'} {A : Ty}
    {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: Δ') A}
    (h : ShiftRead Δ Δ' ρ v v') : Safe v' Measure.Set.univ := by
  induction h with
  | place _ => exact placeAt_safe _ .head
  | pair _ _ ih1 ih2 => exact Safe.pair ih1 ih2
  | unit => exact Safe.unit
  | varBack _ => exact Safe.var _
  | projFst _ ih => exact Safe.projectFirst ih
  | projSnd _ ih => exact Safe.projectSecond ih
  | literal form val => exact Safe.literal form val
  | unary op _ ih => exact Safe.unary op ih
  | binary op _ _ ih1 ih2 => exact Safe.binary op ih1 ih2

theorem ShiftRead.meaning {Δ Δ' : Ctx} {ρ : Renaming Δ Δ'} {A : Ty}
    {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: Δ') A}
    (h : ShiftRead Δ Δ' ρ v v') (s : Safe v Measure.Set.univ) (s' : Safe v' Measure.Set.univ)
    (nodes : (space Nodes).Carrier) (res : (environment Δ).Carrier) (res' : (environment Δ').Carrier)
    (hRes : ∀ {ty : Ty} (w : Var Δ ty), Space.Types.lookup (ρ w) res' = Space.Types.lookup w res) :
    Safe.Meaning.meaning v' s' (nodes, res') = Safe.Meaning.meaning v s (nodes, res) := by
  induction h with
  | place k =>
      refine Subtype.ext ?_
      rw [placeAt_apply, placeAt_apply]
      rfl
  | pair hA hB ihA ihB =>
      rw [Safe.Rules.pair_apply _ _ s' hA.safe' hB.safe',
        Safe.Rules.pair_apply _ _ s (Safe.pair_first s) (Safe.pair_second s)]
      exact Prod.ext (ihA _ _) (ihB _ _)
  | unit =>
      rw [Safe.Rules.unit_apply, Safe.Rules.unit_apply]
  | varBack w =>
      rw [Safe.Values.var_apply, Safe.Values.var_apply]
      exact hRes w
  | projFst hE ih =>
      rw [Safe.Rules.projectFirst_apply _ s' hE.safe',
        Safe.Rules.projectFirst_apply _ s (Safe.projectFirst_child s), ih _ _]
  | projSnd hE ih =>
      rw [Safe.Rules.projectSecond_apply _ s' hE.safe',
        Safe.Rules.projectSecond_apply _ s (Safe.projectSecond_child s), ih _ _]
  | literal form val =>
      rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]
  | unary op hE ih =>
      rw [Safe.Values.unary_apply op _ s' hE.safe',
        Safe.Values.unary_apply op _ s (Safe.unary_operand s), ih _ _]
  | binary op h1 h2 ih1 ih2 =>
      rw [Safe.Values.binary_apply op _ _ s' h1.safe' h2.safe',
        Safe.Values.binary_apply op _ _ s (Safe.binary_left s) (Safe.binary_right s),
        ih1 _ _, ih2 _ _]

/-- Weakening `Reads` across one residual binding `B`. -/
inductive WeakenedReads (B : Ty) {Δ : Ctx} :
    {Γ : Ctx} → Reads Δ [Nodes] Γ → Reads (B :: Δ) [Nodes] Γ → Prop where
  | nil : WeakenedReads B .nil .nil
  | same {Γ : Ctx} (ending : Suffix Γ Δ) :
      WeakenedReads B (.same ending) (.same (.cons ending))
  | cons {Γ : Ctx} {A : Ty} {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: B :: Δ) A}
      {rest : Reads Δ [Nodes] Γ} {rest' : Reads (B :: Δ) [Nodes] Γ} :
      ShiftRead Δ (B :: Δ) (Renaming.weaken B) v v' → WeakenedReads B rest rest' →
      WeakenedReads B (.cons v rest) (.cons v' rest')

theorem WeakenedReads.defined {B : Ty} {Δ Γ : Ctx}
    {reads : Reads Δ [Nodes] Γ} {reads' : Reads (B :: Δ) [Nodes] Γ}
    (h : WeakenedReads B reads reads') : reads.Defined → reads'.Defined := by
  induction h with
  | nil => exact id
  | same _ => exact fun _ => trivial
  | cons hs _ ih => exact fun s => ⟨hs.safe', ih s.2⟩

theorem WeakenedReads.env {B : Ty} {Δ Γ : Ctx}
    {reads : Reads Δ [Nodes] Γ} {reads' : Reads (B :: Δ) [Nodes] Γ}
    (h : WeakenedReads B reads reads') (s : reads.Defined) (s' : reads'.Defined)
    (nodes : (space Nodes).Carrier) (bVal : (space B).Carrier) (res : (environment Δ).Carrier) :
    reads'.env s' ((nodes, ()), (bVal, res)) = reads.env s ((nodes, ()), res) := by
  induction h with
  | nil => rfl
  | same _ => rfl
  | cons hs _ ih =>
      exact Prod.ext (hs.meaning s.1 s'.1 nodes res (bVal, res) fun _ => rfl) (ih s.2 s'.2)

/-- Weakening `Reads` across two residual bindings `B₁ :: B₂ :: Δ` (used by `networkAbsorb`). -/
abbrev weakenTwo (B₁ B₂ : Ty) {Δ : Ctx} : Renaming Δ (B₁ :: B₂ :: Δ) :=
  fun w => .tail (.tail w)

inductive WeakenedReads₂ (B₁ B₂ : Ty) {Δ : Ctx} :
    {Γ : Ctx} → Reads Δ [Nodes] Γ → Reads (B₁ :: B₂ :: Δ) [Nodes] Γ → Prop where
  | nil : WeakenedReads₂ B₁ B₂ .nil .nil
  | same {Γ : Ctx} (ending : Suffix Γ Δ) :
      WeakenedReads₂ B₁ B₂ (.same ending) (.same (.cons (.cons ending)))
  | cons {Γ : Ctx} {A : Ty} {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: B₁ :: B₂ :: Δ) A}
      {rest : Reads Δ [Nodes] Γ} {rest' : Reads (B₁ :: B₂ :: Δ) [Nodes] Γ} :
      ShiftRead Δ (B₁ :: B₂ :: Δ) (weakenTwo B₁ B₂) v v' → WeakenedReads₂ B₁ B₂ rest rest' →
      WeakenedReads₂ B₁ B₂ (.cons v rest) (.cons v' rest')

theorem WeakenedReads₂.defined {B₁ B₂ : Ty} {Δ Γ : Ctx}
    {reads : Reads Δ [Nodes] Γ} {reads' : Reads (B₁ :: B₂ :: Δ) [Nodes] Γ}
    (h : WeakenedReads₂ B₁ B₂ reads reads') : reads.Defined → reads'.Defined := by
  induction h with
  | nil => exact id
  | same _ => exact fun _ => trivial
  | cons hs _ ih => exact fun s => ⟨hs.safe', ih s.2⟩

theorem WeakenedReads₂.env {B₁ B₂ : Ty} {Δ Γ : Ctx}
    {reads : Reads Δ [Nodes] Γ} {reads' : Reads (B₁ :: B₂ :: Δ) [Nodes] Γ}
    (h : WeakenedReads₂ B₁ B₂ reads reads') (s : reads.Defined) (s' : reads'.Defined)
    (nodes : (space Nodes).Carrier) (b1 : (space B₁).Carrier) (b2 : (space B₂).Carrier)
    (res : (environment Δ).Carrier) :
    reads'.env s' ((nodes, ()), (b1, b2, res)) = reads.env s ((nodes, ()), res) := by
  induction h with
  | nil => rfl
  | same _ => rfl
  | cons hs _ ih =>
      exact Prod.ext (hs.meaning s.1 s'.1 nodes res (b1, b2, res) fun _ => rfl) (ih s.2 s'.2)

/-- Structural `Reads.select thin reads = reads'` witness (no `dsimp`). -/
inductive SelectReads {Δ L : Ctx} :
    {Γ Γ' : Ctx} → Drops.Thin Γ Γ' → Reads Δ L Γ → Reads Δ L Γ' → Prop where
  | refl {Γ : Ctx} (reads : Reads Δ L Γ) : SelectReads (.refl Γ) reads reads
  | keep {Γ Γ' : Ctx} {A : Ty} {thin : Drops.Thin Γ Γ'} {v : Val (L ++ Δ) A}
      {rest : Reads Δ L Γ} {rest' : Reads Δ L Γ'} :
      SelectReads thin rest rest' →
      SelectReads (.keep Γ Γ' A thin) (.cons v rest) (.cons v rest')
  | drop {Γ Γ' : Ctx} {A : Ty} {thin : Drops.Thin Γ Γ'} (v : Val (L ++ Δ) A)
      {rest : Reads Δ L Γ} {rest' : Reads Δ L Γ'} :
      SelectReads thin rest rest' →
      SelectReads (.drop Γ Γ' A thin) (.cons v rest) rest'

theorem SelectReads.eq {Δ L Γ Γ' : Ctx} {thin : Drops.Thin Γ Γ'}
    {reads : Reads Δ L Γ} {reads' : Reads Δ L Γ'}
    (h : SelectReads thin reads reads') : Reads.select thin reads = reads' := by
  induction h with
  | refl _ => rfl
  | keep _ ih => exact congrArg (Reads.cons _) ih
  | drop _ _ ih => exact ih

/-- Structural witness for carrying reads across `dropAt turn` during `newest` pruning. -/
inductive CutRead (turn : Nat) (Δ : Ctx) :
    {A : Ty} → Val (Nodes :: Δ) A → Val (Nodes :: Δ) A → Prop where
  | place {oldIdx newIdx : Nat} (hEq : turn + newIdx = oldIdx) :
      CutRead turn Δ (placeAt oldIdx .head) (placeAt newIdx .head)
  | pair {A₁ A₂ : Ty} {a a' : Val (Nodes :: Δ) A₁} {b b' : Val (Nodes :: Δ) A₂} :
      CutRead turn Δ a a' → CutRead turn Δ b b' →
      CutRead turn Δ (.pair a b) (.pair a' b')
  | unit : CutRead turn Δ .unit .unit
  | varBack {A : Ty} (w : Var Δ A) :
      CutRead turn Δ (.var (.tail w)) (.var (.tail w))
  | projFst {A₁ A₂ : Ty} {e e' : Val (Nodes :: Δ) (.product A₁ A₂)} :
      CutRead turn Δ e e' → CutRead turn Δ (.projectFirst e) (.projectFirst e')
  | projSnd {A₁ A₂ : Ty} {e e' : Val (Nodes :: Δ) (.product A₁ A₂)} :
      CutRead turn Δ e e' → CutRead turn Δ (.projectSecond e) (.projectSecond e')
  | literal {A : Ty} (form : LiteralForm .top A) (val : form.Carrier) :
      CutRead turn Δ (.literal form val) (.literal form val)
  | unary {A₁ A₂ : Ty} (op : UnaryOp A₁ A₂) {e e' : Val (Nodes :: Δ) A₁} :
      CutRead turn Δ e e' → CutRead turn Δ (.unary op e) (.unary op e')
  | binary {A₁ A₂ A₃ : Ty} (op : BinaryOp A₁ A₂ A₃)
      {e1 e1' : Val (Nodes :: Δ) A₁} {e2 e2' : Val (Nodes :: Δ) A₂} :
      CutRead turn Δ e1 e1' → CutRead turn Δ e2 e2' →
      CutRead turn Δ (.binary op e1 e2) (.binary op e1' e2')

theorem CutRead.safe' {turn : Nat} {Δ : Ctx} {A : Ty} {v v' : Val (Nodes :: Δ) A}
    (h : CutRead turn Δ v v') : Safe v' Measure.Set.univ := by
  induction h with
  | place _ => exact placeAt_safe _ .head
  | pair _ _ ih1 ih2 => exact Safe.pair ih1 ih2
  | unit => exact Safe.unit
  | varBack _ => exact Safe.var _
  | projFst _ ih => exact Safe.projectFirst ih
  | projSnd _ ih => exact Safe.projectSecond ih
  | literal form val => exact Safe.literal form val
  | unary op _ ih => exact Safe.unary op ih
  | binary op _ _ ih1 ih2 => exact Safe.binary op ih1 ih2

theorem CutRead.meaning {turn : Nat} {Δ : Ctx} {A : Ty} {v v' : Val (Nodes :: Δ) A}
    (h : CutRead turn Δ v v') (s : Safe v Measure.Set.univ) (s' : Safe v' Measure.Set.univ)
    (head : (space Nodes).Carrier) (res : (environment Δ).Carrier) :
    Safe.Meaning.meaning v s (head, res) = Safe.Meaning.meaning v' s' (dropAt turn head, res) := by
  induction h with
  | @place oldIdx newIdx hEq =>
      subst hEq
      exact dropped_place (L := []) turn newIdx s s' head res
  | pair hA hB ihA ihB =>
      rw [Safe.Rules.pair_apply _ _ s (Safe.pair_first s) (Safe.pair_second s),
        Safe.Rules.pair_apply _ _ s' hA.safe' hB.safe']
      exact Prod.ext (ihA _ _) (ihB _ _)
  | unit =>
      rw [Safe.Rules.unit_apply, Safe.Rules.unit_apply]
  | varBack w =>
      rw [Safe.Values.var_apply, Safe.Values.var_apply]
      rfl
  | projFst hE ih =>
      rw [Safe.Rules.projectFirst_apply _ s (Safe.projectFirst_child s),
        Safe.Rules.projectFirst_apply _ s' hE.safe', ih _ _]
  | projSnd hE ih =>
      rw [Safe.Rules.projectSecond_apply _ s (Safe.projectSecond_child s),
        Safe.Rules.projectSecond_apply _ s' hE.safe', ih _ _]
  | literal form val =>
      rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]
  | unary op hE ih =>
      rw [Safe.Values.unary_apply op _ s (Safe.unary_operand s),
        Safe.Values.unary_apply op _ s' hE.safe', ih _ _]
  | binary op h1 h2 ih1 ih2 =>
      rw [Safe.Values.binary_apply op _ _ s (Safe.binary_left s) (Safe.binary_right s),
        Safe.Values.binary_apply op _ _ s' h1.safe' h2.safe', ih1 _ _, ih2 _ _]

inductive CutReads (turn : Nat) {Δ : Ctx} :
    {Γ : Ctx} → Reads Δ [Nodes] Γ → Reads Δ [Nodes] Γ → Prop where
  | nil : CutReads turn .nil .nil
  | same {Γ : Ctx} (ending : Suffix Γ Δ) : CutReads turn (.same ending) (.same ending)
  | cons {Γ : Ctx} {A : Ty} {v v' : Val (Nodes :: Δ) A} {rest rest' : Reads Δ [Nodes] Γ} :
      CutRead turn Δ v v' → CutReads turn rest rest' →
      CutReads turn (.cons v rest) (.cons v' rest')

theorem CutReads.defined {turn : Nat} {Δ Γ : Ctx} {reads reads' : Reads Δ [Nodes] Γ}
    (h : CutReads turn reads reads') : reads'.Defined := by
  induction h with
  | nil => exact trivial
  | same _ => exact trivial
  | cons hc _ ih => exact ⟨hc.safe', ih⟩

theorem CutReads.toStepped {turn : Nat} {Δ Γ : Ctx} {reads reads' : Reads Δ [Nodes] Γ}
    (h : CutReads turn reads reads') : Stepped (L := []) (dropAt turn) reads reads' := by
  induction h with
  | nil => exact .nil
  | same ending => exact .same ending
  | cons hc _ ih =>
      exact .cons (fun _ => hc.safe') (fun s s' head _ rest => hc.meaning s s' head rest) ih

/-- Structural witness that `v` only reads the latent `Nodes` variable `.head`,
so its meaning is invariant when the residual context changes from `Δ` to `Δ'`. -/
inductive LatentOnly {Δ Δ' : Ctx} :
    {A : Ty} → Val (Nodes :: Δ) A → Val (Nodes :: Δ') A → Prop where
  | place (k : Nat) : LatentOnly (placeAt k .head) (placeAt k .head)
  | pair {A₁ A₂ : Ty} {a : Val (Nodes :: Δ) A₁} {a' : Val (Nodes :: Δ') A₁}
      {b : Val (Nodes :: Δ) A₂} {b' : Val (Nodes :: Δ') A₂} :
      LatentOnly a a' → LatentOnly b b' → LatentOnly (.pair a b) (.pair a' b')
  | unit : LatentOnly .unit .unit
  | literal {A : Ty} (form : LiteralForm .top A) (val : form.Carrier) :
      LatentOnly (.literal form val) (.literal form val)

theorem LatentOnly.safe' {Δ Δ' : Ctx} {A : Ty}
    {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: Δ') A} (h : LatentOnly v v') :
    Safe v' Measure.Set.univ := by
  induction h with
  | place _ => exact placeAt_safe _ .head
  | pair _ _ ih1 ih2 => exact Safe.pair ih1 ih2
  | unit => exact Safe.unit
  | literal form val => exact Safe.literal form val

theorem LatentOnly.meaning {Δ Δ' : Ctx} {A : Ty}
    {v : Val (Nodes :: Δ) A} {v' : Val (Nodes :: Δ') A} (h : LatentOnly v v')
    (s : Safe v Measure.Set.univ) (s' : Safe v' Measure.Set.univ)
    (nodes : (space Nodes).Carrier) (res : (environment Δ).Carrier) (res' : (environment Δ').Carrier) :
    Safe.Meaning.meaning v s (nodes, res) = Safe.Meaning.meaning v' s' (nodes, res') := by
  induction h with
  | place k =>
      refine Subtype.ext ?_
      rw [placeAt_apply, placeAt_apply]
      rfl
  | pair hA hB ihA ihB =>
      rw [Safe.Rules.pair_apply _ _ s (Safe.pair_first s) (Safe.pair_second s),
        Safe.Rules.pair_apply _ _ s' hA.safe' hB.safe']
      exact Prod.ext (ihA _ _) (ihB _ _)
  | unit =>
      rw [Safe.Rules.unit_apply, Safe.Rules.unit_apply]
  | literal form val =>
      rw [Safe.Rules.literal_apply, Safe.Rules.literal_apply]

theorem UnpackTerm.places_latentOnly {count : Nat} {Δ Δ' : Ctx} :
    {A : Ty} → (u : UnpackTerm count A) →
    LatentOnly (Δ := Δ) (Δ' := Δ') (u.places .head) (u.places .head)
  | _, .place k _ => .place k
  | _, .pair l r => .pair l.places_latentOnly r.places_latentOnly

/-- Structural witness that `sourceBase.env (reads.env (lat, res)) = residualBase.env res`. -/
inductive ReadsMatchSuffix {Γ₀ Δ : Ctx} :
    {Γ : Ctx} → Suffix Γ₀ Γ → Suffix Γ₀ Δ → Reads Δ [Nodes] Γ → Prop where
  | refl (ending : Suffix Γ₀ Δ) : ReadsMatchSuffix .refl ending (.same ending)
  | cons {Γ : Ctx} {A : Ty} {s : Suffix Γ₀ Γ} {ending : Suffix Γ₀ Δ}
      (v : Val (Nodes :: Δ) A) {reads : Reads Δ [Nodes] Γ} :
      ReadsMatchSuffix s ending reads → ReadsMatchSuffix (.cons s) ending (.cons v reads)

theorem ReadsMatchSuffix.env {Γ₀ Γ Δ : Ctx} {s : Suffix Γ₀ Γ} {ending : Suffix Γ₀ Δ}
    {reads : Reads Δ [Nodes] Γ} (h : ReadsMatchSuffix s ending reads)
    (rSafe : reads.Defined) (lat : (environment [Nodes]).Carrier) (res : (environment Δ).Carrier) :
    s.env (reads.env rSafe (lat, res)) = ending.env res := by
  induction h with
  | refl _ => rfl
  | cons _ _ ih => exact ih rSafe.2

end StructuralReads

section SpelledCalls

/-- Explicit `Phrase.listCons` ruler matching `GaussianVector.ruler`. -/
def rulerVal {c : Ctx} : Nat → Val c Nodes
  | 0 => .listNil
  | n + 1 => .listCons realZero (rulerVal n)

theorem rulerVal_eq_ruler {c : Ctx} : (n : Nat) → rulerVal (c := c) n = ruler n
  | 0 => rfl
  | n + 1 => congrArg (Phrase.listCons realZero) (rulerVal_eq_ruler n)

def fitToCall {c : Ctx} (count : Nat) (rows : Val c Rows) : Val c Rows :=
  ch% fitTo (rulerVal count) rows

theorem fitToCall_eq_fitOf {c : Ctx} (count : Nat) (rows : Val c Rows) :
    fitToCall count rows = fitOf count rows := by
  unfold fitToCall fitOf fitted Phrase.call
  rw [Phrase.subst_comp]
  congr 1
  funext ty v
  cases v with
  | head => rfl
  | tail w =>
      cases w with
      | head =>
          show rulerVal count = (ruler (c := [Rows]) count).subst (onto rows)
          rw [rulerVal_eq_ruler]
          induction count with
          | zero => rfl
          | succ n ih => exact congrArg (Phrase.listCons realZero) ih
      | tail w => nomatch w

private theorem fitOf_subst {source target : Ctx} (count : Nat) (rows : Val source Rows)
    (images : Substitution source target) :
    (fitOf count rows).subst images = fitOf count (rows.subst images) := by
  unfold fitOf Phrase.call
  rw [Phrase.subst_comp]
  congr 1
  funext ty v
  cases v with
  | head => rfl
  | tail v => nomatch v

def growRowsCall {c : Ctx} (count : Nat) (place : Val c Rows)
    (offset : Val c (.real .all)) (coeffs : Val c Nodes) (scale : Val c (.real .positive)) :
    Val c (.product Rows Rows) :=
  ch% growRows (fitToCall 1 [(offset, (coeffs, scale * scale))]) (fitToCall count place)

theorem growRowsCall_eq_extend {c : Ctx} (count : Nat) (place : Val c Rows)
    (offset : Val c (.real .all)) (coeffs : Val c Nodes) (scale : Val c (.real .positive)) :
    growRowsCall count place offset coeffs scale =
      (growFit count).extend.subst (two place (rowBlock.subst (call₃ offset coeffs scale))) := by
  unfold growRowsCall growFit
  dsimp only
  rw [Phrase.call_eq_subst, Phrase.subst_comp]
  congr 1
  funext ty v
  cases v with
  | head =>
      show fitToCall count place = (fitOf count (.var .head)).subst _
      rw [fitToCall_eq_fitOf, fitOf_subst]
      rfl
  | tail w =>
      cases w with
      | head =>
          show fitToCall 1 _ = (fitOf 1 (.var (.tail .head))).subst _
          rw [fitToCall_eq_fitOf, fitOf_subst]
          rfl
      | tail w => nomatch w

def rowsUpdateCall {c : Ctx} (count : Nat) (place : Val c Rows)
    (offset : Val c (.real .all)) (coeffs : Val c Nodes)
    (noise : Val c (.real .positive)) (obs : Val c (.real .all)) :
    Val c (.product (.real .nonneg) Rows) :=
  ch% rowsUpdate ((offset, (coeffs, noise * noise)), obs) (fitToCall count place)

theorem rowsUpdateCall_eq_fitRowsUpdate {c : Ctx} (count : Nat) (place : Val c Rows)
    (offset : Val c (.real .all)) (coeffs : Val c Nodes)
    (noise : Val c (.real .positive)) (obs : Val c (.real .all)) :
    rowsUpdateCall count place offset coeffs noise obs =
      (fitRowsUpdate count).subst
        (two place (seenRow.subst (call₂ obs (grownRow.subst (call₃ offset coeffs noise))))) := by
  unfold rowsUpdateCall fitRowsUpdate
  rw [Phrase.call_eq_subst, Phrase.subst_comp]
  congr 1
  funext ty v
  cases v with
  | head =>
      show fitToCall count place = (fitOf count (.var .head)).subst _
      rw [fitToCall_eq_fitOf, fitOf_subst]
      rfl
  | tail w =>
      cases w with
      | head => rfl
      | tail w => nomatch w

def dropRowsCall {c : Ctx} (keep turn : Nat) (place : Val c Rows) : Val c Rows :=
  ch% dropRows (rulerVal turn) (fitToCall (keep + turn) place)

private theorem rulerVal_subst_onto {c : Ctx} (place : Val c Rows) :
    (m : Nat) → rulerVal (c := c) m = (ruler (c := [Rows]) m).subst (onto place)
  | 0 => rfl
  | m + 1 => congrArg (Phrase.listCons realZero) (rulerVal_subst_onto place m)

theorem dropRowsCall_eq_newestFit {c : Ctx} (keep turn : Nat) (place : Val c Rows) :
    dropRowsCall keep turn place = (newestFit keep (keep + turn)).subst (onto place) := by
  unfold dropRowsCall newestFit
  rw [Phrase.call_eq_subst, Phrase.subst_comp]
  refine congrArg (Phrase.subst dropRows) ?_
  funext ty v
  cases v with
  | head =>
      show fitToCall (keep + turn) place = (fitOf (keep + turn) (.var .head)).subst (onto place)
      rw [fitToCall_eq_fitOf, fitOf_subst]
      rfl
  | tail w =>
      cases w with
      | head =>
          show rulerVal turn = (ruler (c := [Rows]) (keep + turn - keep)).subst (onto place)
          have hSub : keep + turn - keep = turn := by omega
          rw [hSub]
          exact rulerVal_subst_onto place turn
      | tail w => nomatch w

def nodesDrawCall {c : Ctx} (count : Nat) (place : Val c Rows) : Code c .prob Nodes :=
  Phrase.call nodesDraw (Assignment.cons (fitToCall count place) Assignment.nil)

private theorem Safe.of_call₂ {A₁ A₂ : Ty} {t : Ctx} {j : Judgment} (callee : Phrase [A₁, A₂] j)
    {v₁ : Val t A₁} {v₂ : Val t A₂}
    (h₁ : Safe v₁ Measure.Set.univ) (h₂ : Safe v₂ Measure.Set.univ)
    (hCallee : Safe callee Measure.Set.univ) :
    Safe (callee.call (Assignment.cons v₁ (Assignment.cons v₂ Assignment.nil))) Measure.Set.univ :=
  Safe.subst callee (Assignment.cons v₁ (Assignment.cons v₂ Assignment.nil)).substitution
    (fun
      | .head => h₁
      | .tail .head => h₂)
    hCallee

private theorem Safe.Meaning.of_call₂ {A₁ A₂ : Ty} {t : Ctx} {j : Judgment} (callee : Phrase [A₁, A₂] j)
    (hCallee : Safe callee Measure.Set.univ) {v₁ : Val t A₁} {v₂ : Val t A₂}
    (h₁ : Safe v₁ Measure.Set.univ) (h₂ : Safe v₂ Measure.Set.univ)
    (hCall : Safe (callee.call (Assignment.cons v₁ (Assignment.cons v₂ Assignment.nil))) Measure.Set.univ)
    (env : (environment t).Carrier) (a₁ : (space A₁).Carrier) (a₂ : (space A₂).Carrier)
    (ha₁ : Safe.Meaning.meaning v₁ h₁ env = a₁) (ha₂ : Safe.Meaning.meaning v₂ h₂ env = a₂) :
    Safe.Meaning.meaning (callee.call (Assignment.cons v₁ (Assignment.cons v₂ Assignment.nil))) hCall env =
      Safe.Meaning.meaning callee hCallee (a₁, a₂, ()) :=
  Safe.Meaning.subst_at callee hCallee
    (Assignment.cons v₁ (Assignment.cons v₂ Assignment.nil)).substitution
    (fun
      | .head => h₁
      | .tail .head => h₂)
    hCall env (a₁, a₂, ())
    (fun
      | .head => ha₁
      | .tail .head => ha₂)

private theorem drawAll_root_subst_call {Δ : Ctx} {S D A : Ty} (fam : DrawFamily S D) (place : Val Δ S)
    (rest : Code (D :: Δ) .prob A) (callee : Code [S] .prob D) (inner : Val [S] S) (arg : Val Δ S)
    (hDraw : fam.draw = callee.subst (onto inner))
    (hArg : inner.subst (onto place) = arg) :
    Frame.drawAll (.cons (Cell.root fam place) .nil) rest =
      Code.bind (callee.call (Assignment.cons arg Assignment.nil)) rest := by
  refine congrArg (fun d => Code.bind d rest) ?_
  dsimp only [Cell.root]
  rw [hDraw, Phrase.subst_comp]
  refine congrArg (Phrase.subst callee) ?_
  funext ty v
  cases v with
  | head =>
      refine Eq.trans ?_ hArg
      refine congrArg (Phrase.subst inner) ?_
      funext ty' w
      cases w with
      | head =>
          show place.rename (Append.inBack []) = place
          exact place.rename_id
      | tail w => nomatch w
  | tail v => nomatch v

theorem fitDraws_readback_eq {Δ Γ : Ctx} {A : Ty} (count : Nat)
    (retVal : Val (Nodes :: Rows :: Δ) A) (rest : Reads (Rows :: Δ) [Nodes] Γ) :
    (netFrame count (.var .head) (.cons retVal rest)).readback =
      Code.bind (nodesDrawCall count (.var .head)) (Code.ret retVal) :=
  drawAll_root_subst_call (fitDraws count) (.var .head) (Code.ret retVal) nodesDraw (fitted count)
    (fitToCall count (.var .head)) rfl (fitToCall_eq_fitOf count (.var .head)).symm

theorem fitToCall_safe {c : Ctx} (count : Nat) {place : Val c Rows}
    (placeSafe : Safe place Measure.Set.univ) :
    Safe (fitToCall count place) Measure.Set.univ := by
  rw [fitToCall_eq_fitOf]
  exact fitOf_safe count placeSafe

theorem fitToCall_meaning {c : Ctx} (count : Nat) {place : Val c Rows}
    (placeSafe : Safe place Measure.Set.univ)
    (safe : Safe (fitToCall count place) Measure.Set.univ)
    (env : (environment c).Carrier) :
    Safe.Meaning.meaning (fitToCall count place) safe env =
      fitAt count (Safe.Meaning.meaning place placeSafe env) := by
  have hCongr := congrArg (fun f => f env)
    (Safe.Meaning.meaning_congr safe (fitOf_safe count placeSafe) (fitToCall_eq_fitOf count place))
  exact hCongr.trans (meaning_fitOf count placeSafe (fitOf_safe count placeSafe) env)

theorem growRowsCall_safe {c : Ctx} (count : Nat) {place : Val c Rows}
    {offset : Val c (.real .all)} {coeffs : Val c Nodes} {scale : Val c (.real .positive)}
    (placeSafe : Safe place Measure.Set.univ) (offsetSafe : Safe offset Measure.Set.univ)
    (coeffsSafe : Safe coeffs Measure.Set.univ) (scaleSafe : Safe scale Measure.Set.univ) :
    Safe (growRowsCall count place offset coeffs scale) Measure.Set.univ :=
  Safe.of_call₂ growRows
    (fitToCall_safe count placeSafe)
    (fitToCall_safe 1
      (Safe.listCons
        (Safe.pair offsetSafe (Safe.pair coeffsSafe (Safe.binary (.mul rfl) scaleSafe scaleSafe)))
        Safe.listNil))
    growRows_safe

theorem growRowsCall_meaning {c : Ctx} (count : Nat) {place : Val c Rows}
    {offset : Val c (.real .all)} {coeffs : Val c Nodes} {scale : Val c (.real .positive)}
    (placeSafe : Safe place Measure.Set.univ) (offsetSafe : Safe offset Measure.Set.univ)
    (coeffsSafe : Safe coeffs Measure.Set.univ) (scaleSafe : Safe scale Measure.Set.univ)
    (safe : Safe (growRowsCall count place offset coeffs scale) Measure.Set.univ)
    (blockSafe : Safe (rowBlock.subst (call₃ offset coeffs scale)) Measure.Set.univ)
    (env : (environment c).Carrier) :
    Safe.Meaning.meaning (growRowsCall count place offset coeffs scale) safe env =
      (growFit count).extendAt (Safe.Meaning.meaning place placeSafe env)
        (Safe.Meaning.meaning (rowBlock.subst (call₃ offset coeffs scale)) blockSafe env) := by
  let rowList : Val c Rows :=
    .listCons (.pair offset (.pair coeffs (.binary (.mul rfl) scale scale))) .listNil
  have rowListSafe : Safe rowList Measure.Set.univ :=
    Safe.listCons (Safe.pair offsetSafe (Safe.pair coeffsSafe (Safe.binary (.mul rfl) scaleSafe scaleSafe))) Safe.listNil
  have hRowListEq : rowList = rowBlock.subst (call₃ offset coeffs scale) := rfl
  have hSub := Safe.Meaning.of_call₂ growRows growRows_safe
    (fitToCall_safe count placeSafe) (fitToCall_safe 1 rowListSafe) safe env
    (fitAt count (Safe.Meaning.meaning place placeSafe env))
    (fitAt 1 (Safe.Meaning.meaning (rowBlock.subst (call₃ offset coeffs scale)) blockSafe env))
    (fitToCall_meaning count placeSafe _ env)
    ((fitToCall_meaning 1 rowListSafe _ env).trans
      (congrArg (fitAt 1)
        (congrArg (fun f => f env) (Safe.Meaning.meaning_congr rowListSafe blockSafe hRowListEq))))
  exact hSub.trans (growFit_extendAt count _ _).symm

theorem rowsUpdateCall_safe {c : Ctx} (count : Nat) {place : Val c Rows}
    {offset obs : Val c (.real .all)} {coeffs : Val c Nodes} {noise : Val c (.real .positive)}
    (placeSafe : Safe place Measure.Set.univ) (offsetSafe : Safe offset Measure.Set.univ)
    (coeffsSafe : Safe coeffs Measure.Set.univ) (noiseSafe : Safe noise Measure.Set.univ)
    (obsSafe : Safe obs Measure.Set.univ) :
    Safe (rowsUpdateCall count place offset coeffs noise obs) Measure.Set.univ :=
  Safe.of_call₂ rowsUpdate
    (fitToCall_safe count placeSafe)
    (Safe.pair
      (Safe.pair offsetSafe (Safe.pair coeffsSafe (Safe.binary (.mul rfl) noiseSafe noiseSafe)))
      obsSafe)
    rowsUpdate_safe

theorem rowsUpdateCall_meaning {c : Ctx} (count : Nat) {place : Val c Rows}
    {offset obs : Val c (.real .all)} {coeffs : Val c Nodes} {noise : Val c (.real .positive)}
    (placeSafe : Safe place Measure.Set.univ) (offsetSafe : Safe offset Measure.Set.univ)
    (coeffsSafe : Safe coeffs Measure.Set.univ) (noiseSafe : Safe noise Measure.Set.univ)
    (obsSafe : Safe obs Measure.Set.univ)
    (safe : Safe (rowsUpdateCall count place offset coeffs noise obs) Measure.Set.univ)
    (seenSafe : Safe (seenRow.subst (call₂ obs (grownRow.subst (call₃ offset coeffs noise)))) Measure.Set.univ)
    (env : (environment c).Carrier) :
    (Safe.Meaning.meaning (rowsUpdateCall count place offset coeffs noise obs) safe env).1 =
        Safe.Meaning.meaning (fitCell count).weight (fitCell count).weightSafe
          (Safe.Meaning.meaning place placeSafe env,
            Safe.Meaning.meaning (seenRow.subst (call₂ obs (grownRow.subst (call₃ offset coeffs noise)))) seenSafe env, ()) ∧
      (Safe.Meaning.meaning (rowsUpdateCall count place offset coeffs noise obs) safe env).2 =
        Safe.Meaning.meaning (fitCell count).move (fitCell count).moveSafe
          (Safe.Meaning.meaning place placeSafe env,
            Safe.Meaning.meaning (seenRow.subst (call₂ obs (grownRow.subst (call₃ offset coeffs noise)))) seenSafe env, ()) := by
  let seenVal : Val c ObservationTy :=
    .pair (.pair offset (.pair coeffs (.binary (.mul rfl) noise noise))) obs
  have seenValSafe : Safe seenVal Measure.Set.univ :=
    Safe.pair (Safe.pair offsetSafe (Safe.pair coeffsSafe (Safe.binary (.mul rfl) noiseSafe noiseSafe))) obsSafe
  have hSeenEq : seenVal = seenRow.subst (call₂ obs (grownRow.subst (call₃ offset coeffs noise))) := rfl
  let stat := Safe.Meaning.meaning place placeSafe env
  let seen := Safe.Meaning.meaning (seenRow.subst (call₂ obs (grownRow.subst (call₃ offset coeffs noise)))) seenSafe env
  have hSub : Safe.Meaning.meaning (rowsUpdateCall count place offset coeffs noise obs) safe env =
      Safe.Meaning.meaning rowsUpdate rowsUpdate_safe (fitAt count stat, seen, ()) :=
    Safe.Meaning.of_call₂ rowsUpdate rowsUpdate_safe
      (fitToCall_safe count placeSafe) seenValSafe safe env
      (fitAt count stat) seen
      (fitToCall_meaning count placeSafe _ env)
      (congrArg (fun f => f env) (Safe.Meaning.meaning_congr seenValSafe seenSafe hSeenEq))
  have hW : Safe.Meaning.meaning (fitCell count).weight (fitCell count).weightSafe (stat, seen, ()) =
      Safe.Meaning.meaning networkCell.weight networkCell.weightSafe
        (fitAt count stat, seen, ()) :=
    Safe.Meaning.subst_at networkCell.weight networkCell.weightSafe
      (seenGiven count) (seenGiven_safe count) (fitCell count).weightSafe
      (stat, seen, ()) (fitAt count stat, seen, ())
      (seenGiven_agrees count stat seen)
  have hM : Safe.Meaning.meaning (fitCell count).move (fitCell count).moveSafe (stat, seen, ()) =
      Safe.Meaning.meaning networkCell.move networkCell.moveSafe
        (fitAt count stat, seen, ()) :=
    Safe.Meaning.subst_at networkCell.move networkCell.moveSafe
      (seenGiven count) (seenGiven_safe count) (fitCell count).moveSafe
      (stat, seen, ()) (fitAt count stat, seen, ())
      (seenGiven_agrees count stat seen)
  refine ⟨?_, ?_⟩
  · exact (congrArg Prod.fst hSub).trans ((rowsUpdate_fst_eq _ _).trans hW.symm)
  · exact (congrArg Prod.snd hSub).trans ((rowsUpdate_snd_eq _ _).trans hM.symm)

theorem call_normal_eq {Γ : Ctx} (mean : Val Γ (.real .all)) (scale : Val Γ (.real .positive)) :
    Phrase.call normal (Assignment.cons scale (Assignment.cons mean Assignment.nil)) =
      normal.subst (call₂ mean scale) := by
  rw [Phrase.call_eq_subst]

theorem call_normalDensity_eq {Γ : Ctx} (mean : Val Γ (.real .all))
    (noise : Val Γ (.real .positive)) (obs : Val Γ (.real .all)) :
    Phrase.call normalDensity
        (Assignment.cons obs (Assignment.cons noise (Assignment.cons mean Assignment.nil))) =
      normalDensity.subst (call₃ mean noise obs) := by
  rw [Phrase.call_eq_subst]

theorem normalDensity_call_scores {Γ Δ : Ctx} {b : Frame Δ Γ} {V O : Ty}
    {mean obs : Val Γ (.real .all)} {noise : Val Γ (.real .positive)}
    {reading : Val (b.latents ++ Δ) V} {likelihood : Val [V, O] (.real .nonneg)}
    {seen : Val (b.latents ++ Δ) O} {widens : Domain.positive ≤ Domain.nonneg}
    (scored : ScoresAt b (Val.widen widens (normalDensity.subst (call₃ mean noise obs)))
      reading likelihood seen) :
    ScoresAt b (Val.widen widens
      (Phrase.call normalDensity (Assignment.cons obs (Assignment.cons noise (Assignment.cons mean Assignment.nil)))))
      reading likelihood seen := by
  rw [call_normalDensity_eq]
  exact scored

end SpelledCalls

section DirectSteps

private theorem cells_law_single {Δ : Ctx} {S D : Ty} (fam : DrawFamily S D) (place : Val Δ S)
    (safe : (Cells.cons (Cell.root fam place) .nil).Defined) (residual : (environment Δ).Carrier) :
    (Cells.cons (Cell.root fam place) .nil).law safe residual =
      SFinite.map (Space.pair (Hom.identity (space D)) (Hom.constant (space D) (environment []) ()))
        (fam.drawLaw (Safe.Meaning.meaning place safe.1 residual)) := by
  unfold Cells.law
  rw [SFinite.bindContext_apply]
  change SFinite.bind (SFinite.pure (environment []) ()) _ = _
  rw [SFinite.pure_bind]
  change SFinite.bindContext ((Cell.root fam place).kernel safe.1 safe.2.1) _ (residual, ()) = _
  rw [SFinite.bindContext_apply, Cell.kernel_root fam place safe.1 safe.2.1 residual ()]
  rfl

/-- Start a network block with `count` spare nodes from an identity/same-reads empty frame. -/
theorem J.networkStartSame (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {ending : Suffix Γ Δ}
    {M : Code Γ g A} {R : Code Δ h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (inner : J sourceBase residualBase (netFrame count (spare count) (.same ending)) M R after) :
    J sourceBase residualBase ⟨[], .nil, .same ending⟩ M R after :=
  Exchange.J.convert
    (Unread.same_of_unread (Cell.root (fitDraws count) (spare count))
      (Safe.of_pure (spare_pure count) _) (Safe.var _))
    inner

/-- Direct pure `let`-binding elimination with ZERO residual code and ZERO context growth. -/
theorem J.networkLetAlias {Γ Γ₀ Δ Δ₀ L : Ctx} {A C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {cells : Cells Δ L} {reads : Reads Δ L Γ}
    {value : Val Γ A} {valRead : Val (L ++ Δ) A}
    (hMatch : ReadVal reads value valRead)
    {N : Code (A :: Γ) g' C} {R : Code Δ h B} {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) residualBase ⟨L, cells, .cons valRead reads⟩ N R after) :
    J sourceBase residualBase ⟨L, cells, reads⟩ (Code.bind (Code.ret value) N) R after := by
  refine ⟨fun safe => ?_⟩
  have nextSafe : Frame.Defined (⟨L, cells, .cons valRead reads⟩ : Frame Δ (A :: Γ)) :=
    ⟨safe.cells, hMatch.readSafe safe.reads, safe.reads⟩
  obtain ⟨afterSafe, marg⟩ := inner.holds nextSafe
  have bindSafe : Safe (Code.bind (Code.ret value) N) Measure.Set.univ :=
    Safe.bind (Safe.ret hMatch.srcSafe) marg.sourceSafe
  refine ⟨afterSafe, bindSafe, marg.residualSafe, fun residual _ => ?_, marg.keeps⟩
  have hComm := marg.commutes residual trivial
  change SFinite.bind _ _ = SFinite.bind _ _ at hComm ⊢
  refine Eq.trans ?_ hComm
  rw [Drawn.bind_entry, Drawn.bind_entry]
  refine SFinite.bind_congr rfl fun latent => ?_
  change kept (Code.bind (Code.ret value) N) bindSafe
      (Space.productMap (Hom.identity (space C)) sourceBase.env)
      (((Frame.mk L cells reads).drawn safe).readAt residual latent) =
    kept N marg.sourceSafe
      (Space.productMap (Hom.identity (space C)) sourceBase.cons.env)
      (((Frame.mk L cells (.cons valRead reads)).drawn nextSafe).readAt residual latent)
  rw [kept_apply, kept_apply,
    law_bind (Code.ret value) N bindSafe (Safe.ret hMatch.srcSafe) marg.sourceSafe,
    law_ret value (Safe.ret hMatch.srcSafe) hMatch.srcSafe, SFinite.pure_bind]
  change SFinite.bind (law N marg.sourceSafe
      (Safe.Meaning.meaning value hMatch.srcSafe (reads.env safe.reads (latent, residual)),
        reads.env safe.reads (latent, residual))) _ =
    SFinite.bind (law N marg.sourceSafe
      (Safe.Meaning.meaning valRead nextSafe.reads.1 (joinOf (Γ₀ := Δ) L (latent, residual)),
        reads.env safe.reads (latent, residual))) _
  rw [hMatch.meaning safe.reads hMatch.srcSafe nextSafe.reads.1 latent residual]
  rfl

theorem J.networkLetAliasLift {Γ Γ₀ Δ Δ₀ L : Ctx} {A C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {cells : Cells Δ L} {reads : Reads Δ L Γ}
    {value : Val Γ A} {valRead : Val (L ++ Δ) A}
    (hMatch : ReadVal reads value valRead)
    {N : Code (A :: Γ) g' C} {R : Code Δ h B} {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) residualBase ⟨L, cells, .cons valRead reads⟩ N R after) :
    J sourceBase residualBase ⟨L, cells, reads⟩ (Code.bind (Code.lift (Code.ret value)) N) R after := by
  refine ⟨fun safe => ?_⟩
  have nextSafe : Frame.Defined (⟨L, cells, .cons valRead reads⟩ : Frame Δ (A :: Γ)) :=
    ⟨safe.cells, hMatch.readSafe safe.reads, safe.reads⟩
  obtain ⟨afterSafe, marg⟩ := inner.holds nextSafe
  have liftSafe : Safe (Code.lift (Code.ret value)) Measure.Set.univ :=
    Safe.lift (Safe.ret hMatch.srcSafe)
  have bindSafe : Safe (Code.bind (Code.lift (Code.ret value)) N) Measure.Set.univ :=
    Safe.bind liftSafe marg.sourceSafe
  refine ⟨afterSafe, bindSafe, marg.residualSafe, fun residual _ => ?_, marg.keeps⟩
  have hComm := marg.commutes residual trivial
  change SFinite.bind _ _ = SFinite.bind _ _ at hComm ⊢
  refine Eq.trans ?_ hComm
  rw [Drawn.bind_entry, Drawn.bind_entry]
  refine SFinite.bind_congr rfl fun latent => ?_
  change kept (Code.bind (Code.lift (Code.ret value)) N) bindSafe
      (Space.productMap (Hom.identity (space C)) sourceBase.env)
      (((Frame.mk L cells reads).drawn safe).readAt residual latent) =
    kept N marg.sourceSafe
      (Space.productMap (Hom.identity (space C)) sourceBase.cons.env)
      (((Frame.mk L cells (.cons valRead reads)).drawn nextSafe).readAt residual latent)
  rw [kept_apply, kept_apply,
    law_bind (Code.lift (Code.ret value)) N bindSafe liftSafe marg.sourceSafe,
    factors_lift (Code.ret value) liftSafe (Safe.ret hMatch.srcSafe),
    law_ret value (Safe.ret hMatch.srcSafe) hMatch.srcSafe, SFinite.pure_bind]
  change SFinite.bind (law N marg.sourceSafe
      (Safe.Meaning.meaning value hMatch.srcSafe (reads.env safe.reads (latent, residual)),
        reads.env safe.reads (latent, residual))) _ =
    SFinite.bind (law N marg.sourceSafe
      (Safe.Meaning.meaning valRead nextSafe.reads.1 (joinOf (Γ₀ := Δ) L (latent, residual)),
        reads.env safe.reads (latent, residual))) _
  rw [hMatch.meaning safe.reads hMatch.srcSafe nextSafe.reads.1 latent residual]
  rfl

/-- Direct single-step Gaussian network growth (`normal mean scale` -> `growRowsCall`).
Emits already-spelled `Phrase.call` code directly with zero `.unit` bindings, zero
`Cells.pack`/`unpack`, and zero `settle_frame`. -/
theorem J.networkGrow (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {reads' : Reads (.product Rows Rows :: Δ) [Nodes] Γ}
    {mean : Val Γ (.real .all)} {scale : Val Γ (.real .positive)}
    {offset' : Val Δ (.real .all)} {coeffs' : Val Δ Nodes} {scale' : Val Δ (.real .positive)}
    (row : RowAt (netFrame count place reads) mean (.var .head) offset' coeffs')
    (hScale : ResidualOf (netFrame count place reads) scale scale')
    (hReads : GrownReads count (.product Rows Rows) reads reads')
    {N : Code (.real .all :: Γ) g' C} {S : Code (.product Rows Rows :: Δ) h B}
    {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) (.cons residualBase)
      (netFrame (count + 1) (.projectFirst (.var .head)) (.cons (placeAt count .head) reads'))
      N S after) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.bind (normal.subst (call₂ mean scale)) N)
      (Code.bind (Code.ret (growRowsCall count place offset' coeffs' scale')) S) after := by
  let b : Frame Δ Γ := netFrame count place reads
  let bNext : Frame (.product Rows Rows :: Δ) (.real .all :: Γ) :=
    netFrame (count + 1) (.projectFirst (.var .head)) (.cons (placeAt count .head) reads')
  let block : Val Δ Rows := rowBlock.subst (call₃ offset' coeffs' scale')
  let carried : Val Δ (.product Rows Rows) := growRowsCall count place offset' coeffs' scale'
  have blockSafe : Safe block Measure.Set.univ :=
    Safe.subst _ _ (images₃ row.offsetSafe row.coefficientsSafe hScale.resSafe) rowBlock_safe
  have normalSafe : Safe (normal.subst (call₂ mean scale)) Measure.Set.univ :=
    Safe.subst _ _ (images₂ row.meanSafe hScale.srcSafe) normal_safe
  refine ⟨fun safe => ?_⟩
  have placeSafe : Safe place Measure.Set.univ := safe.cells.1
  have carriedSafe : Safe carried Measure.Set.univ :=
    growRowsCall_safe count placeSafe row.offsetSafe row.coefficientsSafe hScale.resSafe
  have nextSafe : bNext.Defined :=
    ⟨⟨Safe.projectFirst (Safe.var _), Safe.var _, trivial⟩,
      placeAt_safe count .head, hReads.defined safe.reads⟩
  obtain ⟨afterSafe, marg⟩ := inner.holds nextSafe
  have srcBindSafe : Safe (Code.bind (normal.subst (call₂ mean scale)) N) Measure.Set.univ :=
    Safe.bind normalSafe marg.sourceSafe
  have resBindSafe : Safe (Code.bind (Code.ret carried) S) Measure.Set.univ :=
    Safe.bind (Safe.ret carriedSafe) marg.residualSafe
  refine ⟨afterSafe, srcBindSafe, resBindSafe, fun residual _ => ?_,
    fun _ _ _ _ _ h => SFinite.bind_congr rfl fun p => h p trivial⟩
  let statVal : (space Rows).Carrier := Safe.Meaning.meaning place placeSafe residual
  let paramVal : (space Rows).Carrier := Safe.Meaning.meaning block blockSafe residual
  let extVal : (space (.product Rows Rows)).Carrier := (growFit count).extendAt statVal paramVal
  have hCarriedVal : Safe.Meaning.meaning carried carriedSafe residual = extVal :=
    growRowsCall_meaning count placeSafe row.offsetSafe row.coefficientsSafe hScale.resSafe
      carriedSafe blockSafe residual
  have hBlockOne : Meaning.FirstOrder.List.decode paramVal =
      [(Safe.Meaning.meaning offset' row.offsetSafe residual,
        (Safe.Meaning.meaning coeffs' row.coefficientsSafe residual,
          Space.Operations.binaryValue (BinaryOp.mul (d := .positive) (e := .positive) rfl)
            (Safe.Meaning.meaning scale' hScale.resSafe residual,
              Safe.Meaning.meaning scale' hScale.resSafe residual)))] := by
    show Meaning.FirstOrder.List.decode
      (Safe.Meaning.meaning (rowBlock.subst (call₃ offset' coeffs' scale')) blockSafe residual) = _
    rw [meaning_call₃ rowBlock rowBlock_safe row.offsetSafe row.coefficientsSafe hScale.resSafe,
      rowBlock_at, grownRow_at]
  have hParamLen : (rowsOf paramVal).length = 1 :=
    rowsOf_one paramVal _ hBlockOne
  let pairUnit : Hom (space Nodes) (environment [Nodes]) :=
    Space.pair (Hom.identity (space Nodes)) (Hom.constant (space Nodes) (environment []) ())
  have hCellsB : (b.drawn safe).cells residual =
      SFinite.map pairUnit ((fitDraws count).drawLaw statVal) :=
    cells_law_single (fitDraws count) place safe.cells residual
  have hCellsNext : (bNext.drawn nextSafe).cells (extVal, residual) =
      SFinite.map pairUnit ((fitDraws (count + 1)).drawLaw extVal.1) := by
    refine (cells_law_single (fitDraws (count + 1)) (.projectFirst (.var .head)) nextSafe.cells (extVal, residual)).trans ?_
    rw [Safe.Rules.projectFirst_apply _ nextSafe.cells.1 (Safe.var _), Safe.Values.var_apply]
    rfl
  have hEntryNext :
      SFinite.bind ((bNext.drawn nextSafe).entry (extVal, residual))
          (kept N marg.sourceSafe (Space.productMap (Hom.identity (space C)) sourceBase.cons.env)) =
        SFinite.bind ((b.drawn safe).entry residual)
          (kept (Code.bind (normal.subst (call₂ mean scale)) N) srcBindSafe
            (Space.productMap (Hom.identity (space C)) sourceBase.env)) := by
    rw [Drawn.bind_entry, Drawn.bind_entry, hCellsNext, hCellsB, SFinite.bind_map, SFinite.bind_map]
    let readCont : Hom (Space.product (space Nodes) (space Nodes))
        (SFinite.object (Space.product (space C) (environment Γ₀))) :=
      Hom.comp (kept N marg.sourceSafe
          (Space.productMap (Hom.identity (space C)) sourceBase.cons.env))
        (Space.pair
          (Hom.comp (Safe.Meaning.meaning entryOf entryOf_safe)
            (Space.pair (Space.first _ _) (Space.pair (Space.second _ _) (Hom.constant _ _ ()))))
          (Hom.comp (reads.env safe.reads)
            (Space.pair (Space.pair (Space.second _ _) (Hom.constant _ _ ()))
              (Hom.constant _ _ residual))))
    have hFlip := (growFit_flips count statVal paramVal).read readCont
    have hRhs :
        SFinite.bind ((fitDraws (count + 1)).drawLaw extVal.1)
            (SFinite.bindContext ((growFit count).condAt extVal.2) readCont) =
          SFinite.bind ((fitDraws (count + 1)).drawLaw extVal.1)
            (Hom.comp (kept N marg.sourceSafe
              (Space.productMap (Hom.identity (space C)) sourceBase.cons.env))
              (Hom.comp (bNext.drawn nextSafe).read
                (Space.pair (Space.pair (Hom.identity _) (Hom.constant _ _ ()))
                  (Hom.constant _ _ (extVal, residual))))) := by
      refine SFinite.bind_congr rfl fun grownNodes => ?_
      rw [SFinite.bindContext_apply]
      have hCond : (growFit count).condAt extVal.2 grownNodes =
          SFinite.pure (space Nodes)
            (Safe.Meaning.meaning (fronted count) (fronted_safe count) ((extVal.2, grownNodes), ())) := by
        show Space.Monad.Laws.embed .prob (space Nodes)
          (Safe.Meaning.meaning ((Phrase.ret frontOf).subst (onto (frontGiven count))) _
            ((extVal.2, grownNodes), ())) = _
        exact law_ret (fronted count) _ (fronted_safe count) ((extVal.2, grownNodes), ())
      rw [hCond, SFinite.pure_bind]
      let oldNodes := Safe.Meaning.meaning (fronted count) (fronted_safe count) ((extVal.2, grownNodes), ())
      have hTake : reals (Space.Comparison.toAtomic listCarrier oldNodes) =
          (reals (Space.Comparison.toAtomic listCarrier grownNodes)).take count := by
        show reals (Space.Comparison.toAtomic listCarrier
          (Safe.Meaning.meaning (frontOf.subst (onto (frontGiven count)))
            (fronted_safe count) ((extVal.2, grownNodes), ()))) = _
        rw [Safe.Meaning.subst_at frontOf frontOf_safe
          (onto (frontGiven count)) (onto_safe (frontGiven_safe count))
          (fronted_safe count) ((extVal.2, grownNodes), ())
          ((fitAt count extVal.2, grownNodes), ())
          (fun | .head => meaning_frontGiven count extVal.2 grownNodes),
          frontOf_apply, length_fitAt]
      have hEntryVal :
          Safe.Meaning.meaning entryOf entryOf_safe (grownNodes, oldNodes, ()) =
            Safe.Meaning.meaning (placeAt count (.head : Var (Nodes :: .product Rows Rows :: Δ) Nodes))
              (placeAt_safe count .head) (grownNodes, (extVal, residual)) := by
        refine Subtype.ext ?_
        rw [entryOf_apply, placeAt_apply, hTake, List.length_take]
        exact entry_min _ _
      have hEnvEq : reads'.env nextSafe.reads.2 ((grownNodes, ()), (extVal, residual)) =
          reads.env safe.reads ((oldNodes, ()), residual) :=
        hReads.env safe.reads nextSafe.reads.2 oldNodes grownNodes hTake extVal residual
      change kept N marg.sourceSafe _
          (Safe.Meaning.meaning entryOf entryOf_safe (grownNodes, oldNodes, ()),
            reads.env safe.reads ((oldNodes, ()), residual)) =
        kept N marg.sourceSafe _
          (Safe.Meaning.meaning (placeAt count .head) nextSafe.reads.1 (grownNodes, (extVal, residual)),
            reads'.env nextSafe.reads.2 ((grownNodes, ()), (extVal, residual)))
      rw [hEntryVal, hEnvEq]
    have hLhs :
        SFinite.bind ((fitDraws count).drawLaw statVal)
            (SFinite.bindContext ((growFit count).kernelAt paramVal)
              (Hom.comp readCont (Space.swap _ _))) =
          SFinite.bind ((fitDraws count).drawLaw statVal)
            (Hom.comp (kept (Code.bind (normal.subst (call₂ mean scale)) N) srcBindSafe
              (Space.productMap (Hom.identity (space C)) sourceBase.env))
              (Hom.comp (b.drawn safe).read
                (Space.pair (Space.pair (Hom.identity _) (Hom.constant _ _ ()))
                  (Hom.constant _ _ residual)))) := by
      refine SFinite.bind_congr rfl fun oldNodes => ?_
      rw [SFinite.bindContext_apply, Chain.kernelAt_apply, growFit_kernel_at count oldNodes paramVal hParamLen]
      change SFinite.bind (law growDraw growDraw_safe (oldNodes, paramVal, ()))
          (Hom.comp (kept N marg.sourceSafe _)
            (Space.pair
              (Hom.comp (Safe.Meaning.meaning entryOf entryOf_safe)
                (Space.pair (Hom.identity _) (Space.pair (Hom.constant _ _ oldNodes) (Hom.constant _ _ ()))))
              (Hom.constant _ _ (reads.env safe.reads ((oldNodes, ()), residual))))) =
        kept (Code.bind (normal.subst (call₂ mean scale)) N) srcBindSafe _ (reads.env safe.reads ((oldNodes, ()), residual))
      rw [kept_apply, law_bind (normal.subst (call₂ mean scale)) N srcBindSafe normalSafe marg.sourceSafe,
        SFinite.bind_assoc]
      have hGrowBind :
          SFinite.bind (law growDraw growDraw_safe (oldNodes, paramVal, ()))
              (Hom.comp (kept N marg.sourceSafe
                  (Space.productMap (Hom.identity (space C)) sourceBase.cons.env))
                (Space.pair
                  (Hom.comp (Safe.Meaning.meaning entryOf entryOf_safe)
                    (Space.pair (Hom.identity _) (Space.pair (Hom.constant _ _ oldNodes) (Hom.constant _ _ ()))))
                  (Hom.constant _ _ (reads.env safe.reads ((oldNodes, ()), residual))))) =
            SFinite.bind (law (normal.subst (call₂ mean scale)) normalSafe (reads.env safe.reads ((oldNodes, ()), residual)))
              (Hom.comp (kept N marg.sourceSafe
                  (Space.productMap (Hom.identity (space C)) sourceBase.cons.env))
                (Space.pair (Hom.identity _) (Hom.constant _ _ (reads.env safe.reads ((oldNodes, ()), residual))))) := by
        let rowVal : (space RowTy).Carrier :=
          (Safe.Meaning.meaning offset' row.offsetSafe residual,
            (Safe.Meaning.meaning coeffs' row.coefficientsSafe residual,
              Space.Operations.binaryValue (BinaryOp.mul (d := .positive) (e := .positive) rfl)
                (Safe.Meaning.meaning scale' hScale.resSafe residual,
                  Safe.Meaning.meaning scale' hScale.resSafe residual)))
        rw [growDraw_one oldNodes paramVal rowVal hBlockOne]
        have hNormLaw :
            law (normal.subst (call₂ mean scale)) normalSafe (reads.env safe.reads ((oldNodes, ()), residual)) =
              law RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian
                RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe
                (Safe.Meaning.meaning (RePPL.Distributions.GaussianVector.Network.stepParameters (c := [Nodes, Rows]))
                  RePPL.Distributions.GaussianVector.NetworkLaw.stepParameters_safe
                  (rowVal, oldNodes, oldNodes, paramVal, ()), ()) := by
          rw [stepParameters_at _ _ _ (Safe.Meaning.meaning mean row.meanSafe (reads.env safe.reads ((oldNodes, ()), residual)))
            (by
              have hr := row.reads safe (oldNodes, ()) residual
              rw [Safe.Values.var_apply] at hr
              exact hr)]
          refine congrArg (Space.Monad.Laws.embed .prob (space (.real .all))).apply ?_
          change Safe.Meaning.meaning (normal.subst (call₂ mean scale)) normalSafe
              ((b.drawn safe).read ((oldNodes, ()), residual)) =
            Safe.Meaning.meaning RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian
              RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe
              ((Safe.Meaning.meaning mean row.meanSafe ((b.drawn safe).read ((oldNodes, ()), residual)),
                rowVal.2.2), ())
          rw [meaning_call₂ normal normal_safe row.meanSafe hScale.srcSafe,
            hScale.same safe (oldNodes, ()) residual,
            RePPL.Inference.Marginal.Normal.normal_at]
        rw [hNormLaw]
        exact drawStep_bind (c := [Nodes, Rows]) rowVal oldNodes (oldNodes, paramVal, ()) _ _ fun node =>
          congrArg (kept N marg.sourceSafe (Space.productMap (Hom.identity (space C)) sourceBase.cons.env))
            (Prod.ext (entry_appended node _ rowVal oldNodes paramVal) rfl)
      rw [hGrowBind]
      refine SFinite.bind_congr rfl fun a => ?_
      change kept N marg.sourceSafe (Space.productMap (Hom.identity (space C)) sourceBase.cons.env)
          (a, reads.env safe.reads ((oldNodes, ()), residual)) =
        SFinite.bind (law N marg.sourceSafe (a, reads.env safe.reads ((oldNodes, ()), residual))) _
      rw [kept_apply]
      rfl
    exact hRhs.symm.trans (hFlip.symm.trans hLhs)
  have hComm := marg.commutes (extVal, residual) trivial
  dsimp only [Square.Commutes] at hComm ⊢
  rw [← hEntryNext, hComm]
  unfold keepAll
  rw [kept_apply, kept_apply,
    law_bind (Code.ret carried) S resBindSafe (Safe.ret carriedSafe) marg.residualSafe residual,
    law_ret carried (Safe.ret carriedSafe) carriedSafe residual, SFinite.pure_bind,
    hCarriedVal, SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun b => ?_
  change SFinite.bind (SFinite.pure (environment (B :: .product Rows Rows :: Δ)) (b, extVal, residual)) _ =
    SFinite.bind (SFinite.pure (environment (B :: Δ)) (b, residual)) _
  rw [SFinite.pure_bind, SFinite.pure_bind]
  rfl

theorem J.networkGrowCall (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {reads' : Reads (.product Rows Rows :: Δ) [Nodes] Γ}
    {mean : Val Γ (.real .all)} {scale : Val Γ (.real .positive)}
    {offset' : Val Δ (.real .all)} {coeffs' : Val Δ Nodes} {scale' : Val Δ (.real .positive)}
    (row : RowAt (netFrame count place reads) mean (.var .head) offset' coeffs')
    (hScale : ResidualOf (netFrame count place reads) scale scale')
    (hReads : GrownReads count (.product Rows Rows) reads reads')
    {N : Code (.real .all :: Γ) g' C} {S : Code (.product Rows Rows :: Δ) h B}
    {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) (.cons residualBase)
      (netFrame (count + 1) (.projectFirst (.var .head)) (.cons (placeAt count .head) reads'))
      N S after) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.bind (Phrase.call normal (Assignment.cons scale (Assignment.cons mean Assignment.nil))) N)
      (Code.bind (Code.ret (growRowsCall count place offset' coeffs' scale')) S) after := by
  rw [call_normal_eq mean scale]
  exact J.networkGrow count row hScale hReads inner

theorem J.networkGrowLift (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {reads' : Reads (.product Rows Rows :: Δ) [Nodes] Γ}
    {mean : Val Γ (.real .all)} {scale : Val Γ (.real .positive)}
    {offset' : Val Δ (.real .all)} {coeffs' : Val Δ Nodes} {scale' : Val Δ (.real .positive)}
    (row : RowAt (netFrame count place reads) mean (.var .head) offset' coeffs')
    (hScale : ResidualOf (netFrame count place reads) scale scale')
    (hReads : GrownReads count (.product Rows Rows) reads reads')
    {N : Code (.real .all :: Γ) g' C} {S : Code (.product Rows Rows :: Δ) h B}
    {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) (.cons residualBase)
      (netFrame (count + 1) (.projectFirst (.var .head)) (.cons (placeAt count .head) reads'))
      N S after) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.bind (Code.lift (normal.subst (call₂ mean scale))) N)
      (Code.bind (Code.ret (growRowsCall count place offset' coeffs' scale')) S) after := by
  have base := J.networkGrow count row hScale hReads inner
  refine ⟨fun safe => ?_⟩
  obtain ⟨afterSafe, marg⟩ := base.holds safe
  have nextSafe : (netFrame (count + 1) (.projectFirst (.var .head)) (.cons (placeAt count .head) reads')).Defined :=
    ⟨⟨Safe.projectFirst (Safe.var _), Safe.var _, trivial⟩,
      placeAt_safe count .head, hReads.defined safe.reads⟩
  obtain ⟨_, innerMarg⟩ := inner.holds nextSafe
  have normalSafe : Safe (normal.subst (call₂ mean scale)) Measure.Set.univ :=
    Safe.subst _ _ (images₂ row.meanSafe hScale.srcSafe) normal_safe
  have liftSafe : Safe (Code.lift (normal.subst (call₂ mean scale))) Measure.Set.univ :=
    Safe.lift normalSafe
  have srcBindSafe : Safe (Code.bind (Code.lift (normal.subst (call₂ mean scale))) N) Measure.Set.univ :=
    Safe.bind liftSafe innerMarg.sourceSafe
  refine ⟨afterSafe, srcBindSafe, marg.residualSafe, fun residual _ => ?_, marg.keeps⟩
  have hComm := marg.commutes residual trivial
  change SFinite.bind _ _ = SFinite.bind _ _ at hComm ⊢
  refine Eq.trans ?_ hComm
  rw [Drawn.bind_entry, Drawn.bind_entry]
  refine SFinite.bind_congr rfl fun latent => ?_
  change kept (Code.bind (Code.lift (normal.subst (call₂ mean scale))) N) srcBindSafe
      (Space.productMap (Hom.identity (space C)) sourceBase.env)
      (((netFrame count place reads).drawn safe).readAt residual latent) =
    kept (Code.bind (normal.subst (call₂ mean scale)) N) marg.sourceSafe
      (Space.productMap (Hom.identity (space C)) sourceBase.env)
      (((netFrame count place reads).drawn safe).readAt residual latent)
  rw [kept_apply, kept_apply,
    law_bind (Code.lift (normal.subst (call₂ mean scale))) N srcBindSafe liftSafe innerMarg.sourceSafe,
    law_bind (normal.subst (call₂ mean scale)) N marg.sourceSafe normalSafe innerMarg.sourceSafe,
    factors_lift (normal.subst (call₂ mean scale)) liftSafe normalSafe]
  rfl

theorem J.networkGrowCallLift (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {reads' : Reads (.product Rows Rows :: Δ) [Nodes] Γ}
    {mean : Val Γ (.real .all)} {scale : Val Γ (.real .positive)}
    {offset' : Val Δ (.real .all)} {coeffs' : Val Δ Nodes} {scale' : Val Δ (.real .positive)}
    (row : RowAt (netFrame count place reads) mean (.var .head) offset' coeffs')
    (hScale : ResidualOf (netFrame count place reads) scale scale')
    (hReads : GrownReads count (.product Rows Rows) reads reads')
    {N : Code (.real .all :: Γ) g' C} {S : Code (.product Rows Rows :: Δ) h B}
    {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) (.cons residualBase)
      (netFrame (count + 1) (.projectFirst (.var .head)) (.cons (placeAt count .head) reads'))
      N S after) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.bind (Code.lift (Phrase.call normal (Assignment.cons scale (Assignment.cons mean Assignment.nil)))) N)
      (Code.bind (Code.ret (growRowsCall count place offset' coeffs' scale')) S) after := by
  rw [call_normal_eq mean scale]
  exact J.networkGrowLift count row hScale hReads inner

/-- Direct fused Gaussian observation absorption (`score (toNNReal (normalDensity mean noise obs))`
-> right-associated `let u := rowsUpdate ...; score u.1; S`). -/
theorem J.networkScore (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {reads' : Reads (.unit :: .product (.real .nonneg) Rows :: Δ) [Nodes] Γ}
    {weightVal : Val Γ (.real .nonneg)}
    {offset' obs' : Val Δ (.real .all)} {coeffs' : Val Δ Nodes} {noise' : Val Δ (.real .positive)}
    (offsetSafe : Safe offset' Measure.Set.univ) (coefficientsSafe : Safe coeffs' Measure.Set.univ)
    (noiseSafe : Safe noise' Measure.Set.univ) (obsSafe : Safe obs' Measure.Set.univ)
    (scored : ScoresAt (netFrame count place reads) weightVal (.var .head) rowLikelihood
      ((seenRow.subst (call₂ obs' (grownRow.subst (call₃ offset' coeffs' noise')))).rename (inBack [Nodes])))
    (hReads : WeakenedReads₂ .unit (.product (.real .nonneg) Rows) reads reads')
    {N : Code (.unit :: Γ) g' C} {S : Code (.unit :: .product (.real .nonneg) Rows :: Δ) h B}
    {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) (.cons (.cons residualBase))
      (netFrame count (.projectSecond (.var (.tail .head))) (.cons .unit reads'))
      N S after) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.bind (Phrase.score weightVal) N)
      (Code.bind (Code.ret (rowsUpdateCall count place offset' coeffs' noise' obs'))
        (Code.bind (Phrase.score (.projectFirst (.var .head))) S)) after := by
  let b : Frame Δ Γ := netFrame count place reads
  let bNext : Frame (.unit :: .product (.real .nonneg) Rows :: Δ) (.unit :: Γ) :=
    netFrame count (.projectSecond (.var (.tail .head))) (.cons .unit reads')
  let obsSeen : Val Δ ObservationTy := seenRow.subst (call₂ obs' (grownRow.subst (call₃ offset' coeffs' noise')))
  let upd : Val Δ (.product (.real .nonneg) Rows) := rowsUpdateCall count place offset' coeffs' noise' obs'
  have weightSafe := scored.weightSafe
  have rowSafe' : Safe (grownRow.subst (call₃ offset' coeffs' noise')) Measure.Set.univ :=
    Safe.subst _ _ (images₃ offsetSafe coefficientsSafe noiseSafe) grownRow_safe
  have obsSeenSafe : Safe obsSeen Measure.Set.univ :=
    Safe.subst _ _ (images₂ obsSafe rowSafe') seenRow_safe
  refine ⟨fun safe => ?_⟩
  have placeSafe : Safe place Measure.Set.univ := safe.cells.1
  have updSafe : Safe upd Measure.Set.univ :=
    rowsUpdateCall_safe count placeSafe offsetSafe coefficientsSafe noiseSafe obsSafe
  have nextSafe : bNext.Defined :=
    ⟨⟨Safe.projectSecond (Safe.var _), Safe.var _, trivial⟩, Safe.unit, hReads.defined safe.reads⟩
  obtain ⟨afterSafe, marg⟩ := inner.holds nextSafe
  have srcBindSafe : Safe (Code.bind (Phrase.score weightVal) N) Measure.Set.univ :=
    Safe.bind (Safe.score weightSafe) marg.sourceSafe
  have scoreHeadSafe : Safe (Phrase.score (.projectFirst (.var (.head : Var (.product (.real .nonneg) Rows :: Δ) _))))
      Measure.Set.univ :=
    Safe.score (Safe.projectFirst (Safe.var _))
  have resInnerSafe : Safe (Code.bind (Phrase.score (.projectFirst (.var .head))) S) Measure.Set.univ :=
    Safe.bind scoreHeadSafe marg.residualSafe
  have resBindSafe : Safe (Code.bind (Code.ret upd) (Code.bind (Phrase.score (.projectFirst (.var .head))) S))
      Measure.Set.univ :=
    Safe.bind (Safe.ret updSafe) resInnerSafe
  refine ⟨afterSafe, srcBindSafe, resBindSafe, fun residual _ => ?_,
    fun _ _ _ _ _ h => SFinite.bind_congr rfl fun p => h p trivial⟩
  let statVal : (space Rows).Carrier := Safe.Meaning.meaning place placeSafe residual
  let seenVal : (space ObservationTy).Carrier := Safe.Meaning.meaning obsSeen obsSeenSafe residual
  let updVal : (space (.product (.real .nonneg) Rows)).Carrier := Safe.Meaning.meaning upd updSafe residual
  have hUpdPair := rowsUpdateCall_meaning count placeSafe offsetSafe coefficientsSafe noiseSafe
    obsSafe updSafe obsSeenSafe residual
  have hFst : updVal.1 = Safe.Meaning.meaning (fitCell count).weight (fitCell count).weightSafe (statVal, seenVal, ()) :=
    hUpdPair.1
  have hSnd : updVal.2 = Safe.Meaning.meaning (fitCell count).move (fitCell count).moveSafe (statVal, seenVal, ()) :=
    hUpdPair.2
  let pairUnit : Hom (space Nodes) (environment [Nodes]) :=
    Space.pair (Hom.identity (space Nodes)) (Hom.constant (space Nodes) (environment []) ())
  have hCellsB : (b.drawn safe).cells residual =
      SFinite.map pairUnit ((fitDraws count).drawLaw statVal) :=
    cells_law_single (fitDraws count) place safe.cells residual
  have hCellsNext : (bNext.drawn nextSafe).cells ((), updVal, residual) =
      SFinite.map pairUnit ((fitDraws count).drawLaw updVal.2) := by
    refine (cells_law_single (fitDraws count) (.projectSecond (.var (.tail .head))) nextSafe.cells ((), updVal, residual)).trans ?_
    rw [Safe.Rules.projectSecond_apply _ nextSafe.cells.1 (Safe.var _), Safe.Values.var_apply]
    rfl
  have hAbs :
      SFinite.weight ((fitCell count).likelihoodAt seenVal) ((fitDraws count).drawLaw statVal) =
        SFinite.scale (space Nodes) (finiteWeight updVal.1, (fitDraws count).drawLaw updVal.2) := by
    have ha := fitCell_absorbs count statVal seenVal
    rw [hFst, hSnd]
    exact ha
  have hWeightMatch : ∀ nodes : (space Nodes).Carrier,
      Safe.Meaning.meaning weightVal weightSafe (reads.env safe.reads ((nodes, ()), residual)) =
        Safe.Meaning.meaning (fitCell count).likelihood (fitCell count).likelihoodSafe (nodes, seenVal, ()) := by
    intro nodes
    have h := scored.scores safe residual (nodes, ())
    rw [Safe.Values.var_apply, meaning_inBack _ obsSeenSafe] at h
    exact h
  have hEntryScaled :
      SFinite.bind ((b.drawn safe).entry residual)
          (kept (Code.bind (Phrase.score weightVal) N) srcBindSafe
            (Space.productMap (Hom.identity (space C)) sourceBase.env)) =
        SFinite.scale _ (finiteWeight updVal.1,
          SFinite.bind ((bNext.drawn nextSafe).entry ((), updVal, residual))
            (kept N marg.sourceSafe
              (Space.productMap (Hom.identity (space C)) sourceBase.cons.env))) := by
    rw [Drawn.bind_entry, Drawn.bind_entry, hCellsB, hCellsNext, SFinite.bind_map, SFinite.bind_map]
    let contOf : Hom (space Nodes) (SFinite.object (Space.product (space C) (environment Γ₀))) :=
      Hom.comp (kept N marg.sourceSafe
          (Space.productMap (Hom.identity (space C)) sourceBase.cons.env))
        (Space.pair (Hom.constant _ _ ())
          (Hom.comp (reads.env safe.reads)
            (Space.pair (Space.pair (Hom.identity _) (Hom.constant _ _ ())) (Hom.constant _ _ residual))))
    have hLhsEq :
        SFinite.bind ((fitDraws count).drawLaw statVal)
            (Hom.comp (Hom.comp (kept (Code.bind (Phrase.score weightVal) N) srcBindSafe
                (Space.productMap (Hom.identity (space C)) sourceBase.env))
              ((b.drawn safe).readAt residual)) pairUnit) =
          SFinite.bind (SFinite.weight ((fitCell count).likelihoodAt seenVal) ((fitDraws count).drawLaw statVal))
            contOf := by
      rw [SFinite.bind_weight]
      refine SFinite.bind_congr rfl fun nodes => ?_
      change kept (Code.bind (Phrase.score weightVal) N) srcBindSafe _ (reads.env safe.reads ((nodes, ()), residual)) =
        SFinite.scale _ (finiteWeight (Safe.Meaning.meaning (fitCell count).likelihood (fitCell count).likelihoodSafe (nodes, seenVal, ())),
          contOf nodes)
      rw [kept_apply, law_bind (Phrase.score weightVal) N srcBindSafe (Safe.score weightSafe) marg.sourceSafe,
        law_score weightVal (Safe.score weightSafe) weightSafe,
        ← SFinite.scale_bind, SFinite.pure_bind, ← SFinite.scale_bind, hWeightMatch nodes]
      refine congrArg (fun law => SFinite.scale _ (_, law)) ?_
      change SFinite.bind (law N marg.sourceSafe ((), reads.env safe.reads ((nodes, ()), residual))) _ =
        kept N marg.sourceSafe (Space.productMap (Hom.identity (space C)) sourceBase.cons.env)
          ((), reads.env safe.reads ((nodes, ()), residual))
      rw [kept_apply]
      rfl
    rw [hLhsEq, hAbs, ← SFinite.scale_bind]
    refine congrArg (fun law => SFinite.scale _ (_, law)) ?_
    refine SFinite.bind_congr rfl fun nodes => ?_
    change kept N marg.sourceSafe _ ((), reads.env safe.reads ((nodes, ()), residual)) =
      kept N marg.sourceSafe _ ((), reads'.env nextSafe.reads.2 ((nodes, ()), ((), updVal, residual)))
    rw [hReads.env safe.reads nextSafe.reads.2 nodes () updVal residual]
  have hComm := marg.commutes ((), updVal, residual) trivial
  dsimp only [Square.Commutes] at hComm ⊢
  rw [hEntryScaled, hComm]
  unfold keepAll
  rw [kept_apply, kept_apply,
    law_bind (Code.ret upd) (Code.bind (Phrase.score (.projectFirst (.var .head))) S)
      resBindSafe (Safe.ret updSafe) resInnerSafe residual,
    law_ret upd (Safe.ret updSafe) updSafe residual, SFinite.pure_bind]
  change SFinite.scale _ (finiteWeight updVal.1, _) =
    SFinite.bind (SFinite.bind (law (Code.bind (Phrase.score (.projectFirst (.var .head))) S) resInnerSafe (updVal, residual)) _) _
  rw [law_bind (Phrase.score (.projectFirst (.var .head))) S resInnerSafe scoreHeadSafe marg.residualSafe (updVal, residual),
    law_score _ scoreHeadSafe (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply,
    ← SFinite.scale_bind, SFinite.pure_bind, ← SFinite.scale_bind, ← SFinite.scale_bind,
    SFinite.bind_assoc, SFinite.bind_assoc]
  refine congrArg (fun law => SFinite.scale _ (finiteWeight updVal.1, law)) ?_
  refine SFinite.bind_congr rfl fun b => ?_
  change SFinite.bind (SFinite.pure (environment (B :: .unit :: .product (.real .nonneg) Rows :: Δ))
      (b, (), updVal, residual)) _ =
    SFinite.bind (SFinite.pure (environment (B :: Δ)) (b, residual)) _
  rw [SFinite.pure_bind, SFinite.pure_bind]
  rfl

theorem J.networkAbsorb (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {reads' : Reads (.unit :: .product (.real .nonneg) Rows :: Δ) [Nodes] Γ}
    {mean obs : Val Γ (.real .all)} {noise : Val Γ (.real .positive)}
    {offset' obs' : Val Δ (.real .all)} {coeffs' : Val Δ Nodes} {noise' : Val Δ (.real .positive)}
    {widens : Domain.positive ≤ Domain.nonneg}
    (row : RowAt (netFrame count place reads) mean (.var .head) offset' coeffs')
    (hNoise : ResidualOf (netFrame count place reads) noise noise')
    (hObs : ResidualOf (netFrame count place reads) obs obs')
    (hReads : WeakenedReads₂ .unit (.product (.real .nonneg) Rows) reads reads')
    {N : Code (.unit :: Γ) g' C} {S : Code (.unit :: .product (.real .nonneg) Rows :: Δ) h B}
    {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) (.cons (.cons residualBase))
      (netFrame count (.projectSecond (.var (.tail .head))) (.cons .unit reads'))
      N S after) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.bind (Phrase.score (Val.widen widens (normalDensity.subst (call₃ mean noise obs)))) N)
      (Code.bind (Code.ret (rowsUpdateCall count place offset' coeffs' noise' obs'))
        (Code.bind (Phrase.score (.projectFirst (.var .head))) S)) after :=
  J.networkScore count row.offsetSafe row.coefficientsSafe hNoise.resSafe hObs.resSafe
    (scores_residual hObs hNoise row) hReads inner

theorem J.networkAbsorbCall (count : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {C B : Ty} {g' h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {reads' : Reads (.unit :: .product (.real .nonneg) Rows :: Δ) [Nodes] Γ}
    {mean obs : Val Γ (.real .all)} {noise : Val Γ (.real .positive)}
    {offset' obs' : Val Δ (.real .all)} {coeffs' : Val Δ Nodes} {noise' : Val Δ (.real .positive)}
    {widens : Domain.positive ≤ Domain.nonneg}
    (row : RowAt (netFrame count place reads) mean (.var .head) offset' coeffs')
    (hNoise : ResidualOf (netFrame count place reads) noise noise')
    (hObs : ResidualOf (netFrame count place reads) obs obs')
    (hReads : WeakenedReads₂ .unit (.product (.real .nonneg) Rows) reads reads')
    {N : Code (.unit :: Γ) g' C} {S : Code (.unit :: .product (.real .nonneg) Rows :: Δ) h B}
    {after : Frame (B :: Δ₀) (C :: Γ₀)}
    (inner : J (.cons sourceBase) (.cons (.cons residualBase))
      (netFrame count (.projectSecond (.var (.tail .head))) (.cons .unit reads'))
      N S after) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.bind (Phrase.score (Val.widen widens
        (Phrase.call normalDensity (Assignment.cons obs (Assignment.cons noise (Assignment.cons mean Assignment.nil)))))) N)
      (Code.bind (Code.ret (rowsUpdateCall count place offset' coeffs' noise' obs'))
        (Code.bind (Phrase.score (.projectFirst (.var .head))) S)) after := by
  rw [call_normalDensity_eq mean noise obs]
  exact J.networkAbsorb count row hNoise hObs hReads inner

/-- Direct `newest` pruning step with already-spelled `dropRowsCall`, structural `SelectReads`,
`CutReads`, and `WeakenedReads` (zero `dsimp`, zero `settle_frame`). -/
theorem J.networkPrune (keep turn : Nat) {Γ Γ' Γ₀ Δ Δ₀ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {sourceBase' : Suffix Γ₀ Γ'} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ} {readsSel readsCut : Reads Δ [Nodes] Γ'}
    {readsWeak : Reads (Rows :: Δ) [Nodes] Γ'}
    (thin : Drops.Thin Γ Γ')
    (suffixEq : ∀ {ty : Ty} (v : Var Γ₀ ty), dropThinToRenaming thin (sourceBase'.var v) = sourceBase.var v)
    {M : Code Γ g A} {M₀ : Code Γ' g A}
    (drops : Drops Γ Γ' thin (.code g A) M M₀)
    (hSel : SelectReads thin reads readsSel)
    (hCut : CutReads turn readsSel readsCut)
    (hWeak : WeakenedReads Rows readsCut readsWeak)
    {R : Code (Rows :: Δ) h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (inner : J sourceBase' (.cons residualBase)
      (netFrame keep (.var .head) readsWeak) M₀ R after) :
    J sourceBase residualBase (netFrame (keep + turn) place reads) M
      (Code.bind (Code.ret (dropRowsCall keep turn place)) R) after := by
  rw [dropRowsCall_eq_newestFit keep turn place]
  refine J.thinSource thin suffixEq drops ?_
  change J sourceBase' residualBase
    (netFrame (keep + turn) place (Reads.select thin reads)) M₀ _ after
  rw [hSel.eq]
  refine J.letNewest keep turn hCut.toStepped ?_
  refine Exchange.J.convert (fun safe => ?_) inner
  have hOld : readsCut.Defined := hCut.defined
  have nextSafe : Frame.Defined (netFrame keep (.var .head) readsWeak) :=
    ⟨safe.cells, hWeak.defined hOld⟩
  refine ⟨nextSafe, fun residual => ?_⟩
  rw [Drawn.entry_apply, Drawn.entry_apply]
  refine SFinite.bind_congr rfl fun latent => ?_
  refine congrArg (SFinite.pure _) ?_
  change (readsCut.weaken Rows).env safe.reads (latent, residual) =
    readsWeak.env nextSafe.reads (latent, residual)
  have h1 := Reads.env_weaken Rows readsCut hOld safe.reads latent residual.1 residual.2
  have h2 := hWeak.env hOld nextSafe.reads latent.1 residual.1 residual.2
  exact h1.trans h2.symm

/-- Direct `newest` pruning step without thinning (when all prefix reads are kept). -/
theorem J.networkPruneNoThin (keep turn : Nat) {Γ Γ₀ Δ Δ₀ : Ctx} {A B : Ty} {g h : Grade}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ}
    {place : Val Δ Rows} {reads readsCut : Reads Δ [Nodes] Γ}
    {readsWeak : Reads (Rows :: Δ) [Nodes] Γ}
    (hCut : CutReads turn reads readsCut)
    (hWeak : WeakenedReads Rows readsCut readsWeak)
    {M : Code Γ g A} {R : Code (Rows :: Δ) h B} {after : Frame (B :: Δ₀) (A :: Γ₀)}
    (inner : J sourceBase (.cons residualBase)
      (netFrame keep (.var .head) readsWeak) M R after) :
    J sourceBase residualBase (netFrame (keep + turn) place reads) M
      (Code.bind (Code.ret (dropRowsCall keep turn place)) R) after := by
  rw [dropRowsCall_eq_newestFit keep turn place]
  refine J.letNewest keep turn hCut.toStepped ?_
  refine Exchange.J.convert (fun safe => ?_) inner
  have hOld : readsCut.Defined := hCut.defined
  have nextSafe : Frame.Defined (netFrame keep (.var .head) readsWeak) :=
    ⟨safe.cells, hWeak.defined hOld⟩
  refine ⟨nextSafe, fun residual => ?_⟩
  rw [Drawn.entry_apply, Drawn.entry_apply]
  refine SFinite.bind_congr rfl fun latent => ?_
  refine congrArg (SFinite.pure _) ?_
  have h1 := Reads.env_weaken Rows readsCut hOld safe.reads latent residual.1 residual.2
  have h2 := hWeak.env hOld nextSafe.reads latent.1 residual.1 residual.2
  exact h1.trans h2.symm

/-- Direct return into a network frame (used at end of loop `start` and `each`).
Emits `Code.ret place` directly with zero `.unit` wrappers and zero `through_value`. -/
theorem J.networkReturnInto (count : Nat) {Γ Γ₀ Δ : Ctx} {A : Ty}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Γ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {value : Val Γ A} {valRead : Val (Nodes :: Δ) A} {targetRead : Val (Nodes :: Rows :: Γ₀) A}
    (hMatch : ReadVal reads value valRead)
    (hLatent : LatentOnly valRead targetRead)
    (hSuffix : ReadsMatchSuffix sourceBase residualBase reads) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.ret value) (Code.ret place)
      (netFrame count (.var .head) (.cons targetRead (.same (.cons .refl)))) := by
  refine ⟨fun safe => ?_⟩
  have placeSafe : Safe place Measure.Set.univ := safe.cells.1
  have afterSafe : Frame.Defined (netFrame count (.var .head) (.cons targetRead (.same (.cons .refl)))) :=
    ⟨⟨Safe.var _, Safe.var _, trivial⟩, hLatent.safe', trivial⟩
  refine ⟨afterSafe, Safe.ret hMatch.srcSafe, Safe.ret placeSafe, fun residual _ => ?_,
    fun _ _ _ _ _ h => SFinite.bind_congr rfl fun p => h p trivial⟩
  dsimp only [Square.Commutes]
  rw [Drawn.bind_entry]
  unfold keepAll
  rw [kept_apply, law_ret place (Safe.ret placeSafe) placeSafe residual, SFinite.pure_bind]
  change SFinite.bind (((netFrame count place reads).drawn safe).cells residual) _ =
    SFinite.bind (SFinite.pure (environment (Rows :: Δ)) (Safe.Meaning.meaning place placeSafe residual, residual)) _
  rw [SFinite.pure_bind]
  change SFinite.bind (((netFrame count place reads).drawn safe).cells residual) _ =
    ((netFrame count (.var .head) (.cons targetRead (.same (.cons .refl)))).drawn afterSafe).entry
      (Safe.Meaning.meaning place placeSafe residual, residualBase.env residual)
  rw [Drawn.entry_apply]
  let pairUnit : Hom (space Nodes) (environment [Nodes]) :=
    Space.pair (Hom.identity (space Nodes)) (Hom.constant (space Nodes) (environment []) ())
  have hCells1 : ((netFrame count place reads).drawn safe).cells residual =
      SFinite.map pairUnit ((fitDraws count).drawLaw (Safe.Meaning.meaning place placeSafe residual)) :=
    cells_law_single (fitDraws count) place safe.cells residual
  have hCells2 : ((netFrame count (.var .head) (.cons targetRead (.same (.cons .refl)))).drawn afterSafe).cells
      (Safe.Meaning.meaning place placeSafe residual, residualBase.env residual) =
      SFinite.map pairUnit ((fitDraws count).drawLaw (Safe.Meaning.meaning place placeSafe residual)) := by
    refine (cells_law_single (fitDraws count) (.var .head) afterSafe.cells _).trans ?_
    exact congrArg (SFinite.map pairUnit) (congrArg (fitDraws count).drawLaw
      (Safe.Values.var_apply (.head : Var (Rows :: Γ₀) Rows) afterSafe.cells.1 _))
  rw [hCells1, hCells2, SFinite.bind_map, SFinite.bind_map]
  refine SFinite.bind_congr rfl fun nodes => ?_
  change kept (Code.ret value) (Safe.ret hMatch.srcSafe)
      (Space.productMap (Hom.identity (space A)) sourceBase.env)
      (reads.env safe.reads ((nodes, ()), residual)) =
    SFinite.pure (environment (A :: Γ₀))
      (Safe.Meaning.meaning targetRead afterSafe.reads.1 (nodes, Safe.Meaning.meaning place placeSafe residual, residualBase.env residual),
        residualBase.env residual)
  rw [kept_apply, law_ret value (Safe.ret hMatch.srcSafe) hMatch.srcSafe, SFinite.pure_bind]
  refine congrArg (SFinite.pure _) (Prod.ext ?_ ?_)
  · exact (hMatch.meaning safe.reads hMatch.srcSafe (hMatch.readSafe safe.reads) (nodes, ()) residual).trans
      (hLatent.meaning (hMatch.readSafe safe.reads) afterSafe.reads.1 nodes residual _)
  · exact hSuffix.env safe.reads (nodes, ()) residual

theorem J.networkReturnIntoLift (count : Nat) {Γ Γ₀ Δ : Ctx} {A : Ty}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Γ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {value : Val Γ A} {valRead : Val (Nodes :: Δ) A} {targetRead : Val (Nodes :: Rows :: Γ₀) A}
    (hMatch : ReadVal reads value valRead)
    (hLatent : LatentOnly valRead targetRead)
    (hSuffix : ReadsMatchSuffix sourceBase residualBase reads) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.lift (Code.ret value)) (Code.ret place)
      (netFrame count (.var .head) (.cons targetRead (.same (.cons .refl)))) :=
  Leaves.J.lift (J.networkReturnInto count hMatch hLatent hSuffix)

/-- Convert a network exit frame's `UnpackTerm.places` read into its linear `O(d)` `popReal` unpack. -/
theorem J.networkConvertReadback (count : Nat) {Γ : Ctx} {A : Ty} {g h : Grade}
    {b : Frame Γ Γ} {M : Code Γ g A} {R : Code Γ h Rows}
    (uTerm : UnpackTerm count A)
    (inner : J .refl .refl b M R
      (netFrame count (.var .head) (.cons (uTerm.places .head) (.same (.cons .refl))))) :
    J .refl .refl b M R
      (netFrame count (.var .head) (.cons (uTerm.unpack .head) (.same (.cons .refl)))) :=
  Exchange.J.convert_exit inner
    (Restate.same_of_reads
      (.cons (fun _ => uTerm.unpack_safe .head)
        (fun s s' lat res => (uTerm.unpack_eq_places .head s' s (lat.1, res)).symm)
        (.refl _)))

/-- Direct final return of a network program using linear `O(d)` `popReal` unpack. -/
theorem J.networkReturnFinal (count : Nat) {Γ Γ₀ Δ : Ctx} {A : Ty}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Γ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {value : Val Γ A} {valRead : Val (Nodes :: Δ) A} (uTerm : UnpackTerm count A)
    (hMatch : ReadVal reads value valRead)
    (hLatent : LatentOnly (Δ := Δ) (Δ' := Rows :: Γ₀) valRead (uTerm.places .head))
    (hSuffix : ReadsMatchSuffix sourceBase residualBase reads) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.ret value) (Code.ret place)
      (netFrame count (.var .head) (.cons (uTerm.unpack .head) (.same (.cons .refl)))) :=
  Exchange.J.convert_exit
    (J.networkReturnInto count hMatch hLatent hSuffix)
    (Restate.same_of_reads
      (.cons (fun _ => uTerm.unpack_safe .head)
        (fun s s' lat res => (uTerm.unpack_eq_places .head s' s (lat.1, res)).symm)
        (.refl _)))

theorem J.networkReturnFinalLift (count : Nat) {Γ Γ₀ Δ : Ctx} {A : Ty}
    {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Γ₀ Δ}
    {place : Val Δ Rows} {reads : Reads Δ [Nodes] Γ}
    {value : Val Γ A} {valRead : Val (Nodes :: Δ) A} (uTerm : UnpackTerm count A)
    (hMatch : ReadVal reads value valRead)
    (hLatent : LatentOnly (Δ := Δ) (Δ' := Rows :: Γ₀) valRead (uTerm.places .head))
    (hSuffix : ReadsMatchSuffix sourceBase residualBase reads) :
    J sourceBase residualBase (netFrame count place reads)
      (Code.lift (Code.ret value)) (Code.ret place)
      (netFrame count (.var .head) (.cons (uTerm.unpack .head) (.same (.cons .refl)))) :=
  Leaves.J.lift (J.networkReturnFinal count uTerm hMatch hLatent hSuffix)

/-- Eliminate a redundant trailing `bind R (ret .head)` residual redex directly in `J`. -/
theorem J.elimTrailingRet {Γ Δ : Ctx} {A B : Ty} {g h : Grade}
    {b : Frame Δ Γ} {M : Code Γ g A} {R : Code Δ h B}
    {after : Frame (B :: Δ) (A :: Γ)}
    (inner : J .refl .refl b M (Code.bind R (Code.ret (.var .head))) after) :
    J .refl .refl b M R after := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨afterSafe, marg⟩ := inner.holds safe
  have rSafe : Safe R Measure.Set.univ := Safe.bind_source marg.residualSafe
  refine ⟨afterSafe, marg.sourceSafe, rSafe, fun residual _ => ?_,
    fun _ _ _ _ _ h => SFinite.bind_congr rfl fun p => h p trivial⟩
  have hComm := marg.commutes residual trivial
  dsimp only [Square.Commutes] at hComm ⊢
  refine hComm.trans ?_
  unfold keepAll
  rw [kept_apply, kept_apply,
    law_bind R (Code.ret (.var .head)) marg.residualSafe rSafe (Safe.ret (Safe.var _))]
  refine SFinite.bind_congr ?_ fun _ => rfl
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun bVal => ?_
  change SFinite.bind (law (Code.ret (.var .head)) (Safe.ret (Safe.var _)) (bVal, residual)) _ =
    SFinite.pure (environment (B :: Δ)) (bVal, residual)
  rw [law_ret (.var .head) (Safe.ret (Safe.var _)) (Safe.var _) (bVal, residual),
    Safe.Values.var_apply, SFinite.pure_bind]
  rfl

/-- Direct `J.foldM` wrapper using `ResidualOf` (avoiding kernel `b.translate` `rfl`) and
normalizing `invariant.pass E` structurally. -/
theorem J.networkLoop (keep : Nat) {Γ : Ctx} {E S : Ty} {g h₀ h₁ : Grade}
    {b : Frame Γ Γ} {initial : Code Γ g S} {step : Code (E :: S :: Γ) g S}
    {rows : Val Γ (.list E)} {rows' : Val Γ (.list E)}
    {initial' : Code Γ h₀ Rows} {step' : Code (E :: Rows :: Γ) h₁ Rows}
    (uTerm : UnpackTerm keep S)
    (hRows : ResidualOf b rows rows')
    (start : J .refl .refl b initial initial'
      (netFrame keep (.var .head) (.cons (uTerm.places .head) (.same (.cons .refl)))))
    (each : J (.cons (.cons .refl)) (.cons (.cons .refl))
      (netFrame keep (.var (.tail .head))
        (.cons (.var (.tail .head))
          (.cons (uTerm.places .head) (.same (.cons (.cons .refl))))))
      step step'
      (netFrame keep (.var .head) (.cons (uTerm.places .head) (.same (.cons .refl))))) :
    J .refl .refl b (Code.foldM initial step rows)
      (Code.foldM (raiseRight h₁ initial') (raiseLeft h₀ step') rows')
      (netFrame keep (.var .head) (.cons (uTerm.places .head) (.same (.cons .refl)))) := by
  let inv : Frame (Rows :: Γ) (S :: Γ) :=
    netFrame keep (.var .head) (.cons (uTerm.places .head) (.same (.cons .refl)))
  have hEachPass : J (.cons (.cons .refl)) (.cons (.cons .refl)) (inv.pass E) step step' inv := by
    refine Exchange.J.convert (fun safe => ?_) each
    have nextSafe : Frame.Defined (netFrame (Δ := E :: Rows :: Γ) (Γ := E :: S :: Γ) keep
        (.var (.tail .head))
        (.cons (.var (.tail .head)) (.cons (uTerm.places .head) (.same (.cons (.cons .refl)))))) := by
      refine Frame.Defined.mk ?_ ?_
      · exact ⟨Safe.var _, Safe.var _, trivial⟩
      · exact ⟨Safe.var _, uTerm.places_safe .head, trivial⟩
    refine ⟨nextSafe, fun residual => ?_⟩
    rw [Drawn.entry_apply, Drawn.entry_apply]
    have hCells : ((inv.pass E).drawn safe).cells residual =
        ((netFrame (Δ := E :: Rows :: Γ) (Γ := E :: S :: Γ) keep (.var (.tail .head))
          (.cons (.var (.tail .head)) (.cons (uTerm.places .head) (.same (.cons (.cons .refl)))))).drawn
          nextSafe).cells residual := by
      have h1 : ((inv.pass E).drawn safe).cells residual =
          SFinite.map (Space.pair (Hom.identity (space Nodes)) (Hom.constant (space Nodes) (environment []) ()))
            ((fitDraws keep).drawLaw (Safe.Meaning.meaning ((Val.var .head : Val (Rows :: Γ) Rows).weaken E)
              safe.cells.1 residual)) :=
        cells_law_single (fitDraws keep) ((Val.var .head : Val (Rows :: Γ) Rows).weaken E) safe.cells residual
      have h2 := cells_law_single (fitDraws keep) (.var (.tail .head) : Val (E :: Rows :: Γ) Rows)
        nextSafe.cells residual
      refine h1.trans (Eq.trans ?_ h2.symm)
      refine congrArg (SFinite.map _) (congrArg (fitDraws keep).drawLaw ?_)
      exact (Safe.Meaning.weaken (.var .head : Val (Rows :: Γ) Rows) (Safe.var _) safe.cells.1
        residual.1 residual.2).trans
        ((Safe.Values.var_apply (.head : Var (Rows :: Γ) Rows) (Safe.var _) residual.2).trans
          (Safe.Values.var_apply (.tail .head : Var (E :: Rows :: Γ) Rows) nextSafe.cells.1 residual).symm)
    rw [hCells]
    refine SFinite.bind_congr rfl fun latent => ?_
    refine congrArg (SFinite.pure _) ?_
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change Safe.Meaning.meaning ((uTerm.places .head).rename (underFront (Renaming.weaken E) [Nodes]))
        safe.reads.2.1 (latent.1, residual) =
      Safe.Meaning.meaning (uTerm.places .head) nextSafe.reads.2.1 (latent.1, residual)
    have hRen := Safe.Meaning.rename_at (uTerm.places .head) (uTerm.places_safe .head)
      (underFront (Renaming.weaken E) [Nodes]) safe.reads.2.1 (latent.1, residual) (latent.1, residual.2)
      (fun w => lookup_underFront (Renaming.weaken E) residual residual.2 (fun _ => rfl) [Nodes] latent w)
    exact hRen.trans
      ((uTerm.places_latentOnly (Δ := Rows :: Γ) (Δ' := E :: Rows :: Γ)).meaning
        (uTerm.places_safe .head) nextSafe.reads.2.1 latent.1 residual.2 residual)
  refine ⟨fun safe => ?_⟩
  obtain ⟨invSafe, startMarg⟩ := start.holds safe
  have passed := inv.pass_defined E invSafe
  obtain ⟨_, eachMarg⟩ := hEachPass.holds passed
  refine ⟨invSafe, ?_⟩
  have entry : ((inv.pass E).drawn passed).entry = ((inv.drawn invSafe).pass E).entry :=
    Hom.ext fun point => inv.pass_entry E invSafe passed point
  rw [entry] at eachMarg
  have start' : Marg (fun _ => True) (b.drawn safe).entry initial (Hom.identity _)
      (raiseRight h₁ initial') (inv.drawn invSafe).entry fun _ => True :=
    Marg.residual_congr startMarg (Loop.safe_raiseRight h₁ startMarg.residualSafe)
      (Loop.factors_raiseRight h₁ initial')
  have each' : Marg (fun _ => True) ((inv.drawn invSafe).pass E).entry step dropRow
      (raiseLeft h₀ step') (Hom.comp (inv.drawn invSafe).entry dropRow) fun _ => True :=
    Marg.residual_congr eachMarg (Loop.safe_raiseLeft h₀ eachMarg.residualSafe)
      (Loop.factors_raiseLeft h₀ step')
  exact Marg.loop hRows.srcSafe hRows.resSafe start' each'
    (Drawn.shares (b.drawn safe) _ _ fun point _ latent => hRows.same safe latent point)
    fun _ _ => trivial

/-- Direct `Plain` proof for a network collapse with `nodesDrawCall` readback
(zero `plain_exhibit` tactic execution!), intended for direct `Collapsed.mk` assembly. -/
theorem collapsedNetwork_plain {Γ : Ctx} {grade : Grade} {A : Ty}
    (count : Nat) (residual : Code Γ grade Rows)
    (retVal : Val (Nodes :: Rows :: Γ) A) :
    Plain
      (Collapse.mk grade Rows residual
        (netFrame count (.var .head) (.cons retVal (.same (.cons .refl))))
        (netFrame count (.var .head) (.cons retVal (.same (.cons .refl)))).readback)
      (Collapse.mk grade Rows residual
        (netFrame count (.var .head) (.cons retVal (.same (.cons .refl))))
        (Code.bind (nodesDrawCall count (.var .head)) (Code.ret retVal))) :=
  ⟨congrArg (Collapse.mk grade Rows residual
      (netFrame count (.var .head) (.cons retVal (.same (.cons .refl)))))
    (fitDraws_readback_eq count retVal (.same (.cons .refl)))⟩

/-- Direct `Collapsed.mk` packaging with already-spelled `residual` and `nodesDrawCall` readback. -/
noncomputable def collapsedNetwork {Γ : Ctx} {g grade : Grade} {A : Ty} {M : Code Γ g A}
    (count : Nat) (residual : Code Γ grade Rows)
    (retVal : Val (Nodes :: Rows :: Γ) A)
    (derivation : J .refl .refl (Frame.same Γ) M residual
      (netFrame count (.var .head) (.cons retVal (.same (.cons .refl))))) :
    Frame.Collapsed M :=
  Frame.Collapsed.mk grade Rows residual
    (netFrame count (.var .head) (.cons retVal (.same (.cons .refl))))
    (Code.bind (nodesDrawCall count (.var .head)) (Code.ret retVal))
    derivation
    (collapsedNetwork_plain count residual retVal)

end DirectSteps

end RePPL.Inference.Marginal.Network.Direct

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
