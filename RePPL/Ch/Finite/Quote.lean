import RePPL.Ch.Finite.Sound.Trust
import RePPL.Ch.Semantics.Uniform
import Trust.Claim

/-! # Quoting a term as Church value code

An answer delivers Church code, and over exact reals its value is a term. A
term quotes to value code that computes it: a rational is a literal, the field
operations are the real rows, and `exp`, `log`, the root and π are the rows at
`ℝ>0` that compute them. Quotation is typed, so a term lands at `ℝ` or at
`ℝ>0`, and a logarithm or a root quotes only where its argument quotes at
`ℝ>0`. `quote?_denote` states that the quoted code means the term's real on
the semantic base.

`value?` runs closed value code on the term evaluator, where every comparison
it makes decides. A delivered scalar is checked by running it, and
`value?_embed` states that its real is the embedding of the value it runs to.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Real Problib.Measure.Real Problib.Real.Construction Problib.Probability

/-- The two scalar carriers a term quotes at. -/
inductive Quoted where
  | real
  | positive
deriving DecidableEq, Repr

namespace Quoted

/-- The Church type a carrier names. -/
abbrev ty : Quoted → Ty
  | real => .real
  | positive => .positive

/-- The real a semantic value of the carrier is. -/
abbrev toReal : (carrier : Quoted) → carrier.ty.denote Semantics.base → Carrier
  | real, value => value
  | positive, value => value.val

end Quoted

/-- Quote a term as value code at a carrier. `none` where the term has no
quotation there: a non-positive literal, or any form other than a positive
literal, `exp`, a root, π or a positive sum, product or quotient, at `ℝ>0`;
and a logarithm or a root whose argument does not quote at `ℝ>0`. -/
def quote? {context : Ctx} : (carrier : Quoted) → Term → Option (context ⊢ carrier.ty)
  | .real, .rat value => some (.real value)
  | .real, .add left right => do
      some (.realAdd (← quote? .real left) (← quote? .real right))
  | .real, .sub left right => do
      some (.realSub (← quote? .real left) (← quote? .real right))
  | .real, .mul left right => do
      some (.realMul (← quote? .real left) (← quote? .real right))
  | .real, .div left right => do
      some (.realDiv (← quote? .real left) (← quote? .real right))
  | .real, .neg value => (quote? .real value).map .realNeg
  | .real, .clamp value => (quote? .real value).map fun code => .nnrealToReal (.toNNReal code)
  | .real, .exp value => (quote? .real value).map fun code => .positiveToReal (.expPositive code)
  | .real, .log value => (quote? .positive value).map .logPositive
  | .real, .symbol .lgamma value => (quote? .positive value).map .lgamma
  | .real, .symbol .sin value => (quote? .real value).map .sin
  | .real, .symbol .cos value => (quote? .real value).map .cos
  | .real, .symbol .atan value => (quote? .real value).map .atan
  | .real, .symbol .normalCdf value =>
      (quote? .real value).map fun code => .intervalToReal (.normalCdf code)
  | .real, .symbol .logNormalCdf value => (quote? .real value).map .logNormalCdf
  | .real, .sqrt value =>
      (quote? .positive value).map fun code => .positiveToReal (.positiveSqrt code)
  | .real, .pi => some (.positiveToReal .positivePi)
  | .positive, .rat value => if positive : 0 < value then some (.positive ⟨value, positive⟩) else none
  | .positive, .add left right => do
      some (.positiveAdd (← quote? .positive left) (← quote? .positive right))
  | .positive, .mul left right => do
      some (.positiveMul (← quote? .positive left) (← quote? .positive right))
  | .positive, .div left right => do
      some (.positiveDiv (← quote? .positive left) (← quote? .positive right))
  | .positive, .exp value => (quote? .real value).map .expPositive
  | .positive, .sqrt value => (quote? .positive value).map .positiveSqrt
  | .positive, .pi => some .positivePi
  | .positive, .sub _ _ | .positive, .neg _ | .positive, .clamp _ | .positive, .log _
  | .positive, .symbol _ _ => none

/-- Quoted code is pure, and on the semantic base it means the term's real at
every environment. -/
@[trust_claim] theorem quote?_denote {context : Ctx} :
    (carrier : Quoted) → (term : Term) → {code : context ⊢ carrier.ty} →
      quote? carrier term = some code →
        ∃ pure : Pure code, ∀ environment : Env Semantics.base context,
          carrier.toReal (code.eval Semantics.base pure environment) = term.denote
  | .real, .rat value, code, quoted => by
      cases quoted
      exact ⟨rfl, fun _ => rfl⟩
  | .positive, .rat value, code, quoted => by
      simp only [quote?] at quoted
      split at quoted
      · cases quoted
        exact ⟨rfl, fun _ => rfl⟩
      · cases quoted
  | .real, .add left right, code, quoted
  | .real, .sub left right, code, quoted
  | .real, .mul left right, code, quoted
  | .real, .div left right, code, quoted => by
      simp only [quote?, Option.bind_eq_bind] at quoted
      cases leftQuoted : quote? (context := context) .real left with
      | none => simp only [leftQuoted, Option.bind_none] at quoted; cases quoted
      | some leftCode =>
          cases rightQuoted : quote? (context := context) .real right with
          | none =>
              simp only [leftQuoted, rightQuoted, Option.bind_some, Option.bind_none] at quoted
              cases quoted
          | some rightCode =>
              simp only [leftQuoted, rightQuoted, Option.bind_some] at quoted
              cases quoted
              obtain ⟨leftPure, leftDenote⟩ := quote?_denote .real left leftQuoted
              obtain ⟨rightPure, rightDenote⟩ := quote?_denote .real right rightQuoted
              refine ⟨Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩, fun environment => ?_⟩
              have l := leftDenote environment
              have r := rightDenote environment
              simp only [Quoted.toReal] at l r
              simp only [Quoted.toReal, Phrase.eval, BinaryOp.eval, Term.denote, l, r]
              rfl
  | .positive, .add left right, code, quoted
  | .positive, .mul left right, code, quoted
  | .positive, .div left right, code, quoted => by
      simp only [quote?, Option.bind_eq_bind] at quoted
      cases leftQuoted : quote? (context := context) .positive left with
      | none => simp only [leftQuoted, Option.bind_none] at quoted; cases quoted
      | some leftCode =>
          cases rightQuoted : quote? (context := context) .positive right with
          | none =>
              simp only [leftQuoted, rightQuoted, Option.bind_some, Option.bind_none] at quoted
              cases quoted
          | some rightCode =>
              simp only [leftQuoted, rightQuoted, Option.bind_some] at quoted
              cases quoted
              obtain ⟨leftPure, leftDenote⟩ := quote?_denote .positive left leftQuoted
              obtain ⟨rightPure, rightDenote⟩ := quote?_denote .positive right rightQuoted
              refine ⟨Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩, fun environment => ?_⟩
              have l := leftDenote environment
              have r := rightDenote environment
              simp only [Quoted.toReal] at l r
              simp only [Quoted.toReal, Phrase.eval, BinaryOp.eval, Term.denote, ← l, ← r]
              rfl
  | .real, .neg value, code, quoted
  | .real, .clamp value, code, quoted
  | .real, .exp value, code, quoted
  | .real, .symbol .sin value, code, quoted
  | .real, .symbol .cos value, code, quoted
  | .real, .symbol .atan value, code, quoted
  | .real, .symbol .normalCdf value, code, quoted
  | .real, .symbol .logNormalCdf value, code, quoted => by
      simp only [quote?] at quoted
      cases valueQuoted : quote? (context := context) .real value with
      | none => simp only [valueQuoted, Option.map_none] at quoted; cases quoted
      | some valueCode =>
          simp only [valueQuoted, Option.map_some, Option.some.injEq] at quoted
          subst quoted
          obtain ⟨valuePure, valueDenote⟩ := quote?_denote .real value valueQuoted
          refine ⟨valuePure, fun environment => ?_⟩
          have v := valueDenote environment
          simp only [Quoted.toReal] at v
          simp only [Quoted.toReal, Phrase.eval, UnaryOp.eval, Term.denote, v]
          rfl
  | .positive, .exp value, code, quoted => by
      simp only [quote?] at quoted
      cases valueQuoted : quote? (context := context) .real value with
      | none => simp only [valueQuoted, Option.map_none] at quoted; cases quoted
      | some valueCode =>
          simp only [valueQuoted, Option.map_some, Option.some.injEq] at quoted
          subst quoted
          obtain ⟨valuePure, valueDenote⟩ := quote?_denote .real value valueQuoted
          refine ⟨valuePure, fun environment => ?_⟩
          have v := valueDenote environment
          simp only [Quoted.toReal] at v
          simp only [Quoted.toReal, Phrase.eval, UnaryOp.eval, Term.denote, v]
          rfl
  | .real, .log value, code, quoted
  | .real, .symbol .lgamma value, code, quoted
  | .real, .sqrt value, code, quoted
  | .positive, .sqrt value, code, quoted => by
      simp only [quote?] at quoted
      cases valueQuoted : quote? (context := context) .positive value with
      | none => simp only [valueQuoted, Option.map_none] at quoted; cases quoted
      | some valueCode =>
          simp only [valueQuoted, Option.map_some, Option.some.injEq] at quoted
          subst quoted
          obtain ⟨valuePure, valueDenote⟩ := quote?_denote .positive value valueQuoted
          refine ⟨valuePure, fun environment => ?_⟩
          have v := valueDenote environment
          simp only [Quoted.toReal] at v
          simp only [Quoted.toReal, Phrase.eval, UnaryOp.eval, Term.denote, ← v]
          rfl
  | .real, .pi, code, quoted | .positive, .pi, code, quoted => by
      cases quoted
      exact ⟨rfl, fun _ => rfl⟩
  | .positive, .sub _ _, _, quoted | .positive, .neg _, _, quoted
  | .positive, .clamp _, _, quoted | .positive, .log _, _, quoted
  | .positive, .symbol _ _, _, quoted => by cases quoted

/-- Quote a nonnegative term at `ℝ≥0`: a rational as its literal, a term that
quotes at `ℝ>0` through the inclusion, and any other through the clamp of its
real quotation, which keeps it because it is nonnegative. -/
def quoteNN? {context : Ctx} (term : Term) : Option (context ⊢ ℝ≥0) :=
  match term with
  | .rat value => if nonnegative : 0 ≤ value then some (.nnrat ⟨value, nonnegative⟩) else none
  | term => match quote? .positive term with
    | some code => some (.positiveToNNReal code)
    | none => (quote? .real term).map .toNNReal

/-- A nonnegative term's quotation is pure and means its real on the semantic
base. -/
@[trust_claim] theorem quoteNN?_denote {context : Ctx} (weight : NNTerm) {code : context ⊢ ℝ≥0}
    (quoted : quoteNN? weight.val = some code) :
    ∃ pure : Pure code, ∀ environment : Env Semantics.base context,
      code.eval Semantics.base pure environment = weight.denote := by
  obtain ⟨term, nonnegative⟩ := weight
  have general : ∀ code : context ⊢ ℝ≥0,
      (match quote? (context := context) .positive term with
        | some code => some (.positiveToNNReal code)
        | none => (quote? .real term).map .toNNReal) = some code →
      ∃ pure : Pure code, ∀ environment : Env Semantics.base context,
        code.eval Semantics.base pure environment = NNTerm.denote ⟨term, nonnegative⟩ := by
    intro code quoted
    split at quoted
    · rename_i positiveCode positiveQuoted
      cases quoted
      obtain ⟨pure, denote⟩ := quote?_denote .positive term positiveQuoted
      exact ⟨pure, fun environment => NNReal.ext (denote environment)⟩
    · cases realQuoted : quote? (context := context) .real term with
      | none => simp only [realQuoted, Option.map_none] at quoted; cases quoted
      | some realCode =>
          simp only [realQuoted, Option.map_some, Option.some.injEq] at quoted
          subst quoted
          obtain ⟨pure, denote⟩ := quote?_denote .real term realQuoted
          refine ⟨pure, fun environment => NNReal.ext ?_⟩
          show NNReal.toReal (NNReal.ofReal (realCode.eval Semantics.base pure environment)) = _
          rw [show realCode.eval Semantics.base pure environment = term.denote from
            denote environment]
          exact NNReal.toReal_ofReal nonnegative
  cases term with
  | rat value =>
      simp only [quoteNN?] at quoted
      split at quoted
      · cases quoted
        exact ⟨rfl, fun _ => NNReal.ext rfl⟩
      · cases quoted
  | _ => exact general code quoted

/-! ### Running delivered code -/

/-- Run closed value code on the term evaluator: its value where the code is
pure and the checker accepts it, so every comparison it makes decides. -/
def value? {ty : Ty} (code : [] ⊢ ty) : Option (ty.denote base) :=
  if pure : Pure code then
    if accepts code pure () then some (code.eval base pure ()) else none
  else none

/-- Code that runs to a value is pure, and its real is the value's embedding. -/
@[trust_claim] theorem value?_embed {ty : Ty} (result : FirstOrder ty) {code : [] ⊢ ty} {value : ty.denote base}
    (ran : value? code = some value) :
    ∃ pure : Pure code, code.eval Semantics.base pure () = embed result value := by
  unfold value? at ran
  split at ran
  · rename_i pure
    split at ran
    · rename_i accepted
      cases ran
      exact ⟨pure, eval_embed (context := []) True.intro result code pure () accepted⟩
    · cases ran
  · cases ran

end RePPL.Ch.Finite
