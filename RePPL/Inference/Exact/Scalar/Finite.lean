module

public import RePPL.Inference.Exact.Scalar
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Ch.Exact.Representation.Trust
public import RePPL.Ch.Syntax.Notation
public import RePPL.Ch.Syntax.Binding.Hold
public import RePPL.Ch.Meaning.Space.Memo
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Law.Continuous.Law.Scalar

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.FirstOrder.Values
open Ch.Exact.Representation Ch.Exact.Term
open Probability Probability.Discrete Probability.QuasiBorel

variable {Γ : Ctx}

def rational? (scalar : Scalar Γ) (input : Env Ch.Exact.Core.base Γ) : Option NNRat :=
  if Ch.Exact.Check.accepts scalar.value scalar.executable input then
    NNTerm.rational? (scalar.value.eval Ch.Exact.Core.base scalar.executable input)
  else none

@[trust_claim] theorem rational?_spec (environment : Ch.Carrier.Space.FirstOrderContext Γ)
    {scalar : Scalar Γ} {input : Env Ch.Exact.Core.base Γ} {q : NNRat}
    (found : scalar.rational? input = some q) :
    scalar.eval (ofAtomicEnvironmentHom environment (embedEnv environment input)) =
      (NNTerm.ofNNRat q).denote := by
  unfold rational? at found
  split at found
  · rename_i accepted
    rw [eval_ofAtomic, Trust.eval_embed environment (.real .nonneg) _ _ input accepted]
    have eq := NNTerm.rational?_spec found
    rw [eq]
    rfl
  · cases found

open Ch.Surface.Derived.Memo
open Ch.Syntax.Binding.Hold (tuple)

abbrev Inputs (Γ : Ctx) := FiniteKey (tuple Γ)

def inputs? (Γ : Ctx) : Option (Inputs Γ) :=
  (Key.infer (tuple Γ)).bind Ch.Meaning.Space.Memo.finiteKey?

def unpack {base : Base} : (Γ : Ctx) → (tuple Γ).denote base → Env base Γ
  | [], _ => ()
  | _ :: rest, input => (input.1, unpack rest input.2)

def arguments : (Γ : Ctx) → Val Γ (tuple Γ)
  | [] => .unit
  | a :: rest => .pair (.var .head) ((arguments rest).weaken a)

private theorem firstOrder : (Γ : Ctx) → Ch.Syntax.FirstOrder (tuple Γ) →
    Ch.Carrier.Space.FirstOrderContext Γ
  | [], _ => trivial
  | _ :: rest, ev => ⟨ev.product_left, firstOrder rest ev.product_right⟩

private theorem unpack_embed : (Γ : Ctx) → (ev : Ch.Syntax.FirstOrder (tuple Γ)) →
    (x : (tuple Γ).denote Ch.Exact.Core.base) →
    embedEnv (firstOrder Γ ev) (unpack Γ x) = unpack Γ (embed ev x)
  | [], _, _ => rfl
  | _ :: rest, ev, x => Prod.ext rfl (unpack_embed rest ev.product_right x.2)

private theorem unpack_onto : (Γ : Ctx) → (x : Env Ch.Carrier.Base.base Γ) →
    ∃ y, unpack Γ y = x
  | [], () => ⟨(), rfl⟩
  | _ :: rest, x => by
    obtain ⟨y, h⟩ := unpack_onto rest x.2
    exact ⟨(x.1, y), Prod.ext rfl h⟩

def entries? (keys : Inputs Γ) (s : Scalar Γ) : Option (List NNRat) :=
  (keys.keys Ch.Exact.Core.base).mapM fun x => s.rational? (unpack Γ x)

private theorem sameAt {α β : Type} {f g : α → Option β} {inputs : List α} {values : List β}
    (first : inputs.mapM f = some values) (second : inputs.mapM g = some values) :
    ∀ x ∈ inputs, ∃ y, f x = some y ∧ g x = some y := by
  induction inputs generalizing values with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at first second
    obtain ⟨y, h, ys, hs, rfl⟩ := first
    obtain ⟨z, k, zs, ks, e⟩ := second
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact ⟨_, h, k⟩
    exact ih hs ks _ mem

@[trust_claim] theorem agree (keys : Inputs Γ) {s t : Scalar Γ} {entries : List NNRat}
    (first : s.entries? keys = some entries) (second : t.entries? keys = some entries) :
    s.eval = t.eval := by
  let env := firstOrder Γ keys.key.firstOrder
  apply Hom.ext
  intro input
  obtain ⟨x, hx⟩ := unpack_onto Γ (toAtomicEnvironment env input)
  obtain ⟨_, h, k⟩ := sameAt first second _ (keys.mem_keys _ (recast keys.key x))
  have eq := (rational?_spec env h).trans (rational?_spec env k).symm
  rwa [unpack_embed Γ keys.key.firstOrder, embed_recast, hx,
    ofAtomicEnvironment_toAtomicEnvironment] at eq

end RePPL.Inference.Exact.Law.Continuous.Law.Scalar
