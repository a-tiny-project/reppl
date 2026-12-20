module

public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Syntax.Binding.Hold
meta import Trust.Claim

/-!
# The meaning of a phrase that holds literals

A `Held phrase` is a body over a variable for each literal taken out, and the
phrase is the body with the literals substituted back. So by the substitution
theorem the phrase at an environment means the body at that environment
extended by each literal's point (`held_meaning`), wherever the body is safe
everywhere.

The packed body reads one variable, a pair of the literals and the phrase's
own variables. At the pair of the literals' points and a tupled environment it
means the phrase at that environment (`packed_meaning`), which is what a
program of one argument computes when its first component is bound to its held
literals and its second is its caller's argument.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Hold

open Probability Probability.QuasiBorel
open Syntax.Binding Syntax.Binding.Hold

variable {context : Syntax.Core.Ctx}

/-- An environment extended by the point of each held literal. -/
noncomputable def extended : (literals : List Literal) →
    (Space.Types.environment context).Carrier →
    (Space.Types.environment (types literals ++ context)).Carrier
  | [], input => input
  | literal :: rest, input =>
      (Space.Values.literalPoint literal.form literal.value, extended rest input)

/-- Each image of putting the literals back is safe everywhere. -/
theorem close_images (literals : List Literal) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (types literals ++ context) ty),
      Safe (close literals (context := context) boundVar) Measure.Set.univ := by
  induction literals with
  | nil => intro _ boundVar; exact Safe.var boundVar
  | cons literal rest restImages =>
      intro _ boundVar
      exact Safe.subst _ _ restImages
        (Equations.single_images literal.phrase (Safe.literal _ _) boundVar)

/-- Each image of putting the literals back reads the extended environment. -/
theorem close_at (literals : List Literal) (input : (Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (types literals ++ context) ty),
      Meaning.meaning (close literals boundVar) (close_images literals boundVar) input =
        Space.Types.lookup boundVar (extended literals input) := by
  induction literals with
  | nil => intro _ boundVar; exact Values.var_apply boundVar _ input
  | cons literal rest restAt =>
      intro _ boundVar
      exact ((Meaning.subst_at _
            (Equations.single_images literal.phrase (Safe.literal _ _) boundVar) (close rest)
            (close_images rest) _ input (extended rest input) restAt).trans
          (Equations.single_at literal.phrase (Safe.literal _ _) (extended rest input)
            boundVar)).trans
        (congrArg (fun head => Space.Types.lookup boundVar (head, extended rest input))
          (Rules.literal_apply literal.form literal.value _ (extended rest input)))

variable {judgment : Syntax.Core.Judgment} {phrase : Syntax.Core.Phrase context judgment}

/-- A phrase is safe everywhere where a body it restores from is. -/
@[trust_claim] theorem restored (held : Held phrase) (safe : Safe held.body Measure.Set.univ) :
    Safe phrase Measure.Set.univ :=
  held.restores ▸ Safe.subst held.body _ (close_images held.literals) safe

/-- Holding literals separately preserves the meaning of the phrase when we
extend the environment by the values of the held literals. -/
@[trust_claim] theorem held_meaning (held : Held phrase) (safe : Safe held.body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning phrase (restored held safe) input =
      Meaning.meaning held.body safe (extended held.literals input) := by
  obtain ⟨literals, body, restores⟩ := held
  subst restores
  exact Meaning.subst_at body safe (close literals) (close_images literals) _ input _
    (close_at literals input)

/-- An environment as one value: its variables' values, paired from the
newest. -/
noncomputable def tupled : (context : Syntax.Core.Ctx) →
    (Space.Types.environment context).Carrier → (Space.Types.space (tuple context)).Carrier
  | [], _ => ()
  | _ :: rest, input => (input.1, tupled rest input.2)

/-- Each component read from a value safe everywhere is safe everywhere. -/
theorem unpackAt_images (context : Syntax.Core.Ctx) {target : Syntax.Core.Ctx}
    (whole : Syntax.Core.Val target (tuple context)) (wholeSafe : Safe whole Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty),
      Safe (unpackAt context whole boundVar) Measure.Set.univ := by
  induction context with
  | nil => intro _ boundVar; nomatch boundVar
  | cons _ rest restImages =>
      intro _ boundVar
      cases boundVar with
      | head => exact Safe.projectFirst wholeSafe
      | tail boundVar =>
          exact restImages (.projectSecond whole) (Safe.projectSecond wholeSafe) boundVar

/-- Each component read from a value that means a tupled environment is that
environment's variable. -/
theorem unpackAt_at (context : Syntax.Core.Ctx) {target : Syntax.Core.Ctx}
    (whole : Syntax.Core.Val target (tuple context)) (wholeSafe : Safe whole Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (original : (Space.Types.environment context).Carrier)
    (reads : Meaning.meaning whole wholeSafe input = tupled context original) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty),
      Meaning.meaning (unpackAt context whole boundVar)
          (unpackAt_images context whole wholeSafe boundVar) input =
        Space.Types.lookup boundVar original := by
  induction context with
  | nil => intro _ boundVar; nomatch boundVar
  | cons _ rest restAt =>
      intro _ boundVar
      cases boundVar with
      | head =>
          exact (Rules.projectFirst_apply whole _ wholeSafe input).trans (congrArg Prod.fst reads)
      | tail boundVar =>
          exact restAt (.projectSecond whole) (Safe.projectSecond wholeSafe) original.2
            ((Rules.projectSecond_apply whole _ wholeSafe input).trans (congrArg Prod.snd reads))
            boundVar

/-- The held literals as one value: their points, paired from the newest. -/
noncomputable def points : (literals : List Literal) →
    (Space.Types.space (tuple (types literals))).Carrier
  | [] => ()
  | literal :: rest => (Space.Values.literalPoint literal.form literal.value, points rest)

/-- The front of an appended environment as one value. -/
noncomputable def front : (L : Syntax.Core.Ctx) → {Δ : Syntax.Core.Ctx} →
    (Space.Types.environment (L ++ Δ)).Carrier → (Space.Types.space (tuple L)).Carrier
  | [], _, _ => ()
  | _ :: L, _, input => (input.1, front L input.2)

/-- The back of an appended environment. -/
noncomputable def back : (L : Syntax.Core.Ctx) → {Δ : Syntax.Core.Ctx} →
    (Space.Types.environment (L ++ Δ)).Carrier → (Space.Types.environment Δ).Carrier
  | [], _, input => input
  | _ :: L, _, input => back L input.2

theorem front_extended : (literals : List Literal) →
    (input : (Space.Types.environment context).Carrier) →
    front (types literals) (extended literals input) = points literals
  | [], _ => rfl
  | literal :: rest, input =>
      congrArg (Prod.mk (Space.Values.literalPoint literal.form literal.value))
        (front_extended rest input)

theorem back_extended : (literals : List Literal) →
    (input : (Space.Types.environment context).Carrier) →
    back (types literals) (extended literals input) = input
  | [], _ => rfl
  | _ :: rest, input => back_extended rest input

/-- Each variable read from a front value and a back substitution, each safe
everywhere, is safe everywhere. -/
theorem unpackAppend_images (L : Syntax.Core.Ctx) {Δ target : Syntax.Core.Ctx}
    (whole : Syntax.Core.Val target (tuple L)) (wholeSafe : Safe whole Measure.Set.univ)
    (rest : Syntax.Binding.Substitution Δ target)
    (restSafe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Δ ty),
      Safe (rest boundVar) Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (L ++ Δ) ty),
      Safe (unpackAppend L whole rest boundVar) Measure.Set.univ := by
  induction L with
  | nil => intro _ boundVar; exact restSafe boundVar
  | cons _ L restImages =>
      intro _ boundVar
      cases boundVar with
      | head => exact Safe.projectFirst wholeSafe
      | tail boundVar =>
          exact restImages (.projectSecond whole) (Safe.projectSecond wholeSafe) boundVar

/-- Each variable read from a front value that means the front of an
environment, and a back substitution that reads its back, is that
environment's variable. -/
theorem unpackAppend_at (L : Syntax.Core.Ctx) {Δ target : Syntax.Core.Ctx}
    (whole : Syntax.Core.Val target (tuple L)) (wholeSafe : Safe whole Measure.Set.univ)
    (rest : Syntax.Binding.Substitution Δ target)
    (restSafe : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Δ ty),
      Safe (rest boundVar) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (original : (Space.Types.environment (L ++ Δ)).Carrier)
    (reads : Meaning.meaning whole wholeSafe input = front L original)
    (restReads : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Δ ty),
      Meaning.meaning (rest boundVar) (restSafe boundVar) input =
        Space.Types.lookup boundVar (back L original)) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (L ++ Δ) ty),
      Meaning.meaning (unpackAppend L whole rest boundVar)
          (unpackAppend_images L whole wholeSafe rest restSafe boundVar) input =
        Space.Types.lookup boundVar original := by
  induction L with
  | nil => intro _ boundVar; exact restReads boundVar
  | cons _ L restAt =>
      intro _ boundVar
      cases boundVar with
      | head =>
          exact (Rules.projectFirst_apply whole _ wholeSafe input).trans (congrArg Prod.fst reads)
      | tail boundVar =>
          exact restAt (.projectSecond whole) (Safe.projectSecond wholeSafe) original.2
            ((Rules.projectSecond_apply whole _ wholeSafe input).trans (congrArg Prod.snd reads))
            restReads boundVar

/-- Each variable the packing reads is safe everywhere. -/
theorem unpack_images (L Δ : Syntax.Core.Ctx) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (L ++ Δ) ty),
      Safe (unpack L Δ boundVar) Measure.Set.univ :=
  unpackAppend_images L _ (Safe.projectFirst (Safe.var _)) _
    (unpackAt_images Δ _ (Safe.projectSecond (Safe.var _)))

/-- The packed body is safe everywhere where the body is. -/
@[trust_claim] theorem packed_safe (held : Held phrase) (safe : Safe held.body Measure.Set.univ) :
    Safe held.packed Measure.Set.univ :=
  Safe.subst held.body _ (unpack_images _ _) safe

/-- Pack the held values and the original environment into one pair.
Evaluating the packed body on this argument gives the meaning of the original
phrase in that environment. -/
@[trust_claim] theorem packed_meaning (held : Held phrase)
    (safe : Safe held.body Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (argument : (Space.Types.environment
      [.product (tuple (types held.literals)) (tuple context)]).Carrier)
    (reads : argument.1 = (points held.literals, tupled context input)) :
    Meaning.meaning held.packed (packed_safe held safe) argument =
      Meaning.meaning phrase (restored held safe) input :=
  have whole := (Values.var_apply .head _ argument).trans reads
  (Meaning.subst_at held.body safe _ (unpack_images _ _) _ argument
      (extended held.literals input)
      (unpackAppend_at _ _ (Safe.projectFirst (Safe.var _)) _
        (unpackAt_images context _ (Safe.projectSecond (Safe.var _))) argument _
        (((Rules.projectFirst_apply _ _ (Safe.var _) argument).trans
          (congrArg Prod.fst whole)).trans (front_extended held.literals input).symm)
        (fun boundVar =>
          (unpackAt_at context _ (Safe.projectSecond (Safe.var _)) argument input
            ((Rules.projectSecond_apply _ _ (Safe.var _) argument).trans
              (congrArg Prod.snd whole)) boundVar).trans
            (congrArg (Space.Types.lookup boundVar) (back_extended held.literals input).symm)))).trans
    (held_meaning held safe input).symm

end RePPL.Ch.Meaning.Safe.Hold
