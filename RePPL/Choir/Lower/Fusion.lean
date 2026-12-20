module

public import RePPL.Choir.Dialect
public import RePPL.Ch.Syntax.Binding.Renaming

@[expose] public section

/-! # Registered fusions

`emitUnchecked` lowers a bind node by node. Some library code lowers as one backend
operation instead: a sampler whose draw and decoder the backend runs as a single
native operation, for instance. Its library registers a `Fusion`, a reader of the
bind bodies it recognizes. Where a fusion reads a body, a bind of a returned value
into that body lowers to the fusion's operation on the value (`Fused.op`). `emitUnchecked`
reads such binds by the registered fusions (`Fusions`) before it reads them node
by node, so it names no library sampler, and a fused bind needs no source
primitive.

A fusion reads a body renamed under the binder as it reads the body (`rename`).
That the operation has the bind's law is stated with Choir's laws
(`Fusion.Lawful`, in `Choir.Law.Fusion`).

A family exports its fusion as a value and installs no instance. A client selects
the fusions it lowers with from `Fusions.empty`, `Fusions.singleton` and
`Fusions.append`, whose readings are `Fusions.fused?_empty`,
`Fusions.fused?_singleton` and `Fusions.fused?_append`, or imports an assembly
that selects them.
-/

set_option autoImplicit false

namespace RePPL.Choir.Lower.Fusion

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- The backend operation a bind of a returned value lowers to, at the bind's
result type: its mnemonic and attributes. Its one operand is the value. -/
structure Fused (result : Ty) where
  mnemonic : Dialect.Mnemonic
  attributes : List (String × Dialect.Attr)

/-- The operation, reading the value at `level`. -/
def Fused.op {result : Ty} (fused : Fused result) (level : Nat) : Dialect.Op :=
  .mk fused.mnemonic [level] result fused.attributes []

/-- A registered reader of the bind bodies a library's code has. -/
structure _root_.RePPL.Choir.Lower.Fusion where
  /-- The operation a bind of a returned value into the body lowers to, where the
  fusion reads the body. -/
  fused? : {context : Ctx} → {bound : Ty} → {grade : Grade} → {result : Ty} →
    Phrase (bound :: context) (.code grade result) → Option (Fused result)
  /-- A body renamed under the binder reads as the body. -/
  rename : ∀ {source target : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (rename : Renaming source target) (body : Phrase (bound :: source) (.code grade result)),
    fused? (body.rename (Renaming.lift rename)) = fused? body

/-- The fusions `emitUnchecked` reads binds of returned values by, in the order it tries them. -/
class Fusions where
  list : List Fusion

/-- The operation of the first registered fusion that reads the body. -/
def Fusions.fused? [fusions : Fusions] {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Phrase (bound :: context) (.code grade result)) : Option (Fused result) :=
  fusions.list.findSome? fun fusion => fusion.fused? body

theorem Fusions.fused?_rename [fusions : Fusions] {source target : Ctx} {bound : Ty} {grade : Grade}
    {result : Ty} (rename : Renaming source target)
    (body : Phrase (bound :: source) (.code grade result)) :
    Fusions.fused? (body.rename (Renaming.lift rename)) = Fusions.fused? body := by
  unfold Fusions.fused?
  induction fusions.list with
  | nil => rfl
  | cons fusion rest induction =>
      simp only [List.findSome?, fusion.rename rename body]
      cases fusion.fused? body with
      | none => exact induction
      | some _ => rfl

/-- No fusions: every bind lowers node by node. -/
@[instance_reducible] def Fusions.empty : Fusions := ⟨[]⟩

/-- One fusion. -/
@[instance_reducible] def Fusions.singleton (fusion : Fusion) : Fusions := ⟨[fusion]⟩

/-- The left fusions, then the right ones: the left reads a body first. -/
@[instance_reducible] def Fusions.append (left right : Fusions) : Fusions :=
  ⟨left.list ++ right.list⟩

theorem Fusions.fused?_empty {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Phrase (bound :: context) (.code grade result)) :
    @Fusions.fused? Fusions.empty _ _ _ _ body = none :=
  rfl

theorem Fusions.fused?_singleton (fusion : Fusion) {context : Ctx} {bound : Ty} {grade : Grade}
    {result : Ty} (body : Phrase (bound :: context) (.code grade result)) :
    @Fusions.fused? (Fusions.singleton fusion) _ _ _ _ body = fusion.fused? body := by
  change List.findSome? _ [fusion] = _
  simp only [List.findSome?]
  cases fusion.fused? body <;> rfl

theorem Fusions.fused?_append (left right : Fusions) {context : Ctx} {bound : Ty} {grade : Grade}
    {result : Ty} (body : Phrase (bound :: context) (.code grade result)) :
    @Fusions.fused? (Fusions.append left right) _ _ _ _ body =
      (@Fusions.fused? left _ _ _ _ body).or (@Fusions.fused? right _ _ _ _ body) := by
  unfold Fusions.fused?
  change (left.list ++ right.list).findSome? _ = _
  induction left.list with
  | nil => rfl
  | cons fusion rest induction =>
      simp only [List.cons_append, List.findSome?]
      cases fusion.fused? body with
      | none => exact induction
      | some _ => rfl

/-- Whether a phrase is a bind of a returned value that a registered fusion reads. -/
def Fusions.fuses [Fusions] {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Bool
  | _, .bind (.ret _) body => (Fusions.fused? body).isSome
  | _, _ => false

theorem Fusions.fuses_rename [Fusions] {source target : Ctx} {judgment : Judgment}
    (rename : Renaming source target) (phrase : Phrase source judgment) :
    Fusions.fuses (phrase.rename rename) = Fusions.fuses phrase := by
  cases phrase with
  | bind first body =>
      cases first with
      | ret value =>
          show (Fusions.fused? (body.rename rename.lift)).isSome = (Fusions.fused? body).isSome
          rw [Fusions.fused?_rename]
      | _ => (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›)
  | _ => rfl

theorem Fusions.fuses_ret [Fusions] {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (value : Phrase context (.val bound)) (body : Phrase (bound :: context) (.code grade result)) :
    Fusions.fuses (.bind (.ret value) body) = (Fusions.fused? body).isSome :=
  rfl

end RePPL.Choir.Lower.Fusion
