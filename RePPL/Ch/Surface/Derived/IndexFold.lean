module

public import RePPL.Ch.Surface.Derived.Index
public import RePPL.Ch.Surface.Derived.List
import RePPL.Ch.Surface.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.IndexFold

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding

variable {count : Nat} [NeZero count] {context : Ctx} {state : Ty}

def top (length : Nat) (within : length ≤ count) : Shape.Index [count] :=
  (⟨length - 1, by have := Nat.pos_of_neZero count; omega⟩, ())

abbrev Layer (length : Nat) (state : Ty) :=
  Ty.sum .unit (.product (.index [length]) state)

def algebra (length : Nat) (within : length ≤ count)
    (step : Val (.index [count] :: state :: context) state)
    (initial : Val context state) : Val context (.arrow (Layer length state) state) :=
  let last := top length within
  let body : Val (.index [count] :: state :: .product (.index [length]) state ::
      Layer length state :: context) state :=
    step.rename (Renaming.lift (Renaming.lift (Renaming.skip _ (Renaming.weaken _))))
  ch% fun (layer : Layer length state) =>
    match layer with
    | inl _ => initial
    | inr pair =>
      let acc := pair.2
      let i := Val.wrap ((last : Fin [count]) - pair.1)
      body

def _root_.RePPL.Ch.Syntax.Core.Val.foldlPrefix (length : Nat) (within : length ≤ count)
    (step : Val (.index [count] :: state :: context) state)
    (initial : Val context state) : Val context state :=
  .fold (children := Syntax.List.Declaration.children)
    (fields := Syntax.List.Declaration.fields (.index [length])) (sort := 0) (results := [state])
    (algebra length within step initial) (.nullary (.positions [length])) ⟨rfl⟩

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Val.foldlPrefix_size (length : Nat)
    (within : length ≤ count)
    (step : Val (.index [count] :: state :: context) state)
    (initial : Val context state) :
    (Val.foldlPrefix length within step initial).size = step.size + initial.size + 21 := by
  change (algebra length within step initial).size + 1 + 1 = _
  simp only [algebra, Val.wrap, Phrase.size, Phrase.size_rename]
  omega

theorem algebra_pure (length : Nat) (within : length ≤ count)
    {step : Val (.index [count] :: state :: context) state}
    {initial : Val context state} (stepPure : Pure step) (initialPure : Pure initial) :
    Pure (algebra length within step initial) := by
  have result := initial.admitted_total initialPure
  have pair : (Ty.product (.index [length]) state).total = true :=
    Bool.and_eq_true_iff.mpr ⟨rfl, result⟩
  have layer : (Layer length state).total = true := Bool.and_eq_true_iff.mpr ⟨rfl, pair⟩
  simp only [algebra, Val.wrap, Syntax.Core.Pure, Phrase.admitted, Phrase.admitted_rename, result,
    pair, layer, stepPure, initialPure, Bool.and_true, Bool.true_and]
  rfl

theorem _root_.RePPL.Ch.Syntax.Core.Val.foldlPrefix_pure (length : Nat)
    (within : length ≤ count)
    {step : Val (.index [count] :: state :: context) state}
    {initial : Val context state} (stepPure : Pure step) (initialPure : Pure initial) :
    Pure (Val.foldlPrefix length within step initial) := by
  exact Bool.and_eq_true_iff.mpr ⟨initial.admitted_total initialPure,
    Bool.and_eq_true_iff.mpr ⟨algebra_pure length within stepPure initialPure, rfl⟩⟩

end RePPL.Ch.Surface.Derived.IndexFold
