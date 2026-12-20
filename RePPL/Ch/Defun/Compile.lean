module

public import RePPL.Ch.Defun.Realize
public import RePPL.Ch.Syntax.Walk
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# The compiler's plan, and the records and sites it fixes

A derivation of `Translates` certifies defunctionalization against records and
site bodies fixed beforehand. This file builds them from a plan, and holds the
untrusted compiler that finds the plan.

- A **plan** gives each key's layout and a rank. `Plan.records` builds the
  records of a plan whose checks pass (`Plan.checks`): Lean evaluates the
  record equations and the rank condition.
- **Bodies** lay a key's site bodies out as its layout, with their
  translations. `Sites.ofBodies` reads the sites off them.
- **The compiler** (`analyze`) finds a program's sites, the locals each
  captures, each key's layout and rank, and an estimate of the translated size,
  or names the reason it refuses the program (`Refusal`). Nothing it computes is
  trusted: a derivation of `Translates` checks its output.
-/

namespace RePPL.Ch.Defun.Compile

/-! ### Layouts -/

namespace Layout

/-- Lay sites out as a balanced tree, the first half on the left, within a
depth. -/
def _root_.RePPL.Ch.Defun.Records.Layout.ofListWithin :
    Nat → List Syntax.Core.Ctx → Option Records.Layout
  | _, [] => none
  | _, [captures] => some (.leaf captures)
  | 0, _ :: _ :: _ => none
  | depth + 1, sites@(_ :: _ :: _) =>
      match ofListWithin depth (sites.take (sites.length / 2)), ofListWithin depth (sites.drop (sites.length / 2)) with
      | some left, some right => some (.node left right)
      | _, _ => none

/-- Lay sites out as a balanced tree, the first half on the left. Without sites
there is no layout. -/
def _root_.RePPL.Ch.Defun.Records.Layout.ofList (sites : List Syntax.Core.Ctx) :
    Option Records.Layout :=
  Records.Layout.ofListWithin sites.length sites

end Layout

/-! ### Plans and their records -/

/-- Each key's layout, and a rank for each key. A key not listed has no sites,
and rank zero. -/
structure Plan where
  layouts : List (Records.Key × Records.Layout)
  ranks : List (Records.Key × Nat)
  deriving DecidableEq, Repr

namespace Plan

variable (plan : Plan)

/-- A key's layout. -/
def layout (key : Records.Key) : Option Records.Layout := plan.layouts.lookup key

/-- A key's rank. -/
def rank (key : Records.Key) : Nat := (plan.ranks.lookup key).getD 0

/-- Each key's record, unfolded to a depth. -/
def recordAt : Nat → Records.Key → Syntax.Type.Ty
  | 0, _ => .index [0]
  | depth + 1, key =>
      match plan.layout key with
      | some sites => sites.ty (Records.translate (recordAt depth))
      | none => .index [0]

/-- A key's record, unfolded to one past its rank. -/
def record (key : Records.Key) : Syntax.Type.Ty := plan.recordAt (plan.rank key + 1) key

/-- Whether a key's record is its layout's record type, and each capture's
level is at most the key's rank. -/
def checkLayout (key : Records.Key) (sites : Records.Layout) : Bool :=
  decide (plan.record key = sites.ty (Records.translate plan.record)) &&
    sites.captures.all fun captures =>
      captures.all fun capture => decide (Records.level plan.rank capture ≤ plan.rank key)

/-- Whether every listed key passes `checkLayout`. -/
def checks : Bool :=
  plan.layouts.all fun entry =>
    match plan.layout entry.1 with
    | some sites => plan.checkLayout entry.1 sites
    | none => true

/-- A key with a layout is listed. -/
theorem listed_of_lookup :
    {entries : List (Records.Key × Records.Layout)} →
      {key : Records.Key} →
      {sites : Records.Layout} →
      entries.lookup key = some sites →
      ∃ entry ∈ entries, entry.1 = key
  | [], _, _, found => nomatch found
  | (other, layout) :: entries, key, sites, found => by
      cases same : key == other with
      | true => exact ⟨(other, layout), by simp, (beq_iff_eq.mp same).symm⟩
      | false =>
          have rest : entries.lookup key = some sites := by
            simpa only [List.lookup, same] using found
          obtain ⟨entry, mem, named⟩ := listed_of_lookup rest
          exact ⟨entry, List.mem_cons_of_mem _ mem, named⟩

/-- A key with a layout passes `checkLayout`, when the plan's checks pass. -/
theorem checkLayout_of_checks (checked : plan.checks = true) {key : Records.Key}
    {sites : Records.Layout} (found : plan.layout key = some sites) :
    plan.checkLayout key sites = true := by
  obtain ⟨entry, mem, rfl⟩ := listed_of_lookup found
  have entryChecks := List.all_eq_true.mp checked entry mem
  rw [found] at entryChecks
  exact entryChecks

/-- The records of a plan whose checks pass. -/
@[trust_claim] def records (checked : plan.checks = true) : Records where
  layout := plan.layout
  record := plan.record
  rank := plan.rank
  record_some {_ _} found := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (plan.checkLayout_of_checks checked found)).1
  record_none {key} missing := by
    show plan.recordAt (plan.rank key + 1) key = _
    simp only [recordAt, missing]
  ranked {_ _} found path capture mem := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (plan.checkLayout_of_checks checked found)).2 _
      path.captures_mem)
    capture mem)

/-- A plan with one key, of rank zero. -/
def single (key : Records.Key) (layout : Records.Layout) : Plan := ⟨[(key, layout)], [(key, 0)]⟩

theorem single_layout (key : Records.Key) (layout : Records.Layout) :
    (single key layout).layout key = some layout := by
  simp only [single, Plan.layout, List.lookup, beq_self_eq_true]

theorem single_layout_other {key other : Records.Key} (layout : Records.Layout)
    (distinct : other ≠ key) : (single key layout).layout other = none := by
  simp only [single, Plan.layout, List.lookup, beq_false_of_ne distinct]

end Plan

/-! ### Site bodies -/

/-- A key's site bodies laid out as its layout: at each leaf the site's body,
strengthened to its parameters, its captures and the program context, with the
body's translation. -/
inductive Bodies (Γ : Syntax.Core.Ctx) (records : Records) (key : Records.Key) : Records.Layout → Type where
  | leaf {captures : Syntax.Core.Ctx} (source : Syntax.Core.Phrase ((key.parameters ++ captures) ++ Γ) key.body)
      (target : Syntax.Core.Phrase (records.ctx ((key.parameters ++ captures) ++ Γ))
        (records.judgment key.body)) :
      Bodies Γ records key (.leaf captures)
  | node {left right : Records.Layout} :
      Bodies Γ records key left → Bodies Γ records key right →
      Bodies Γ records key (.node left right)

namespace Bodies

variable {Γ : Syntax.Core.Ctx} {records : Records} {key : Records.Key}

/-- The body of the site at a path. -/
def source :
    {layout : Records.Layout} →
      Bodies Γ records key layout →
      (path : layout.Path) →
      Syntax.Core.Phrase ((key.parameters ++ path.captures) ++ Γ) key.body
  | .leaf _, .leaf source _, .here => source
  | .node _ _, .node left _, .left path => left.source path
  | .node _ _, .node _ right, .right path => right.source path

/-- The translated body of the site at a path. -/
def target :
    {layout : Records.Layout} →
      Bodies Γ records key layout →
      (path : layout.Path) →
      Syntax.Core.Phrase (records.ctx ((key.parameters ++ path.captures) ++ Γ))
        (records.judgment key.body)
  | .leaf _, .leaf _ target, .here => target
  | .node _ _, .node left _, .left path => left.target path
  | .node _ _, .node _ right, .right path => right.target path

/-- Whether every body is total. -/
def total : {layout : Records.Layout} → Bodies Γ records key layout → Bool
  | _, .leaf source _ => Translate.total source
  | _, .node left right => left.total && right.total

theorem total_source :
    {layout : Records.Layout} →
      (bodies : Bodies Γ records key layout) →
      bodies.total = true →
      (path : layout.Path) →
      Translate.Total (bodies.source path)
  | .leaf _, .leaf _ _, total, .here => total
  | .node _ _, .node left _, total, .left path =>
      left.total_source (Bool.and_eq_true_iff.mp total).1 path
  | .node _ _, .node _ right, total, .right path =>
      right.total_source (Bool.and_eq_true_iff.mp total).2 path

/-- The bodies of every key of records with one key. -/
def only (key : Records.Key) {layout : Records.Layout} (located : records.layout key = some layout)
    (others : ∀ other : Records.Key, other ≠ key → records.layout other = none)
    (bodies : Bodies Γ records key layout) :
    (other : Records.Key) →
      {layout' : Records.Layout} →
      records.layout other = some layout' →
      Bodies Γ records other layout' :=
  fun other {layout'} found =>
    if same : other = key then
      cast (by
          subst same
          rw [Option.some.inj (located.symm.trans found)]) bodies
    else absurd ((others other same).symm.trans found) fun missing => nomatch missing

theorem only_total (key : Records.Key) {layout : Records.Layout}
    (located : records.layout key = some layout)
    (others : ∀ other : Records.Key, other ≠ key → records.layout other = none)
    (bodies : Bodies Γ records key layout) (total : bodies.total = true) :
    ∀ (other : Records.Key) {layout' : Records.Layout}
      (found : records.layout other = some layout'),
      (only key located others bodies other found).total = true := by
  intro other layout' found
  by_cases same : other = key
  · subst same
    obtain rfl : layout = layout' := Option.some.inj (located.symm.trans found)
    unfold only
    rw [dite_eq_left rfl]
    exact total
  · exact absurd ((others other same).symm.trans found) fun missing => nomatch missing

theorem only_safe (key : Records.Key) {layout : Records.Layout}
    (located : records.layout key = some layout)
    (others : ∀ other : Records.Key, other ≠ key → records.layout other = none)
    (bodies : Bodies Γ records key layout)
    (safe : ∀ path, Meaning.Safe (bodies.source path) Probability.Measure.Set.univ) :
    ∀ (other : Records.Key) {layout' : Records.Layout}
      (found : records.layout other = some layout') (path : layout'.Path),
      Meaning.Safe ((only key located others bodies other found).source path) Probability.Measure.Set.univ := by
  intro other layout' found path
  by_cases same : other = key
  · subst same
    obtain rfl : layout = layout' := Option.some.inj (located.symm.trans found)
    unfold only
    rw [dite_eq_left rfl]
    exact safe path
  · exact absurd ((others other same).symm.trans found) fun missing => nomatch missing

end Bodies

@[trust_claim] def _root_.RePPL.Ch.Defun.Translate.Sites.ofSafeBodies {Γ : Syntax.Core.Ctx}
    {records : Records}
    (bodies : (key : Records.Key) →
      {layout : Records.Layout} → records.layout key = some layout → Bodies Γ records key layout)
    (safe : ∀ (key : Records.Key) {layout : Records.Layout}
      (located : records.layout key = some layout) (path : layout.Path),
      Meaning.Safe ((bodies key located).source path) Probability.Measure.Set.univ)
    (globals : ∀ ty ∈ Γ, Records.closureFree ty = true) : Translate.Sites Γ records where
  source key _ located path := (bodies key located).source path
  target key _ located path := (bodies key located).target path
  safe := safe
  globals := globals

/-- The sites of every key, read off its bodies. -/
@[trust_claim] def _root_.RePPL.Ch.Defun.Translate.Sites.ofBodies {Γ : Syntax.Core.Ctx}
    {records : Records}
    (bodies : (key : Records.Key) →
      {layout : Records.Layout} →
      records.layout key = some layout →
      Bodies Γ records key layout)
    (total : ∀ (key : Records.Key) {layout : Records.Layout}
      (located : records.layout key = some layout),
      (bodies key located).total = true)
    (globals : ∀ ty ∈ Γ, Records.closureFree ty = true) : Translate.Sites Γ records :=
  Translate.Sites.ofSafeBodies bodies
    (fun key _ located path =>
      Realize.safe_of_total _ ((bodies key located).total_source (total key located) path) _) globals

/-! ### The compiler -/

/-- A variable's position, counted from the newest. -/
def varIndex :
    {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} → Syntax.Core.Var context ty → Nat
  | _, _, .head => 0
  | _, _, .tail boundVar => varIndex boundVar + 1

/-- The free variables of a phrase beneath `depth` binders, each counted from
the outermost of them, with repeats. -/
def freeAbove :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Nat →
      List Nat
  | _, _, .var boundVar, depth =>
      if depth ≤ varIndex boundVar then [varIndex boundVar - depth] else []
  | _, _, .unit, _ | _, _, .literal _ _, _ | _, _, .nullary _, _ | _, _, .argsNil, _
  | _, _, .fail, _ => []
  | _, _, .atomEq left right, depth | _, _, .indexEq left right, depth
  | _, _, .indexArith _ left right, depth | _, _, .pair left right, depth
  | _, _, .binary _ left right, depth | _, _, .tensorIndex left right, depth
  | _, _, .dotGeneral _ _ _ left right, depth
  | _, _, .argsCons left right, depth
  | _, _, .app left right, depth => freeAbove left depth ++ freeAbove right depth
  | _, _, .projectFirst child, depth | _, _, .projectSecond child, depth
  | _, _, .inl child, depth | _, _, .inr child, depth | _, _, .unary _ child, depth
  | _, _, .reduce _ _ child, depth | _, _, .ret child, depth
  | _, _, .prim _ child, depth | _, _, .lift child, depth
  | _, _, .score child, depth | _, _, .thunk child, depth
  | _, _, .force child, depth | _, _, .promote child, depth
  | _, _, .normalizeTotal child, depth | _, _, .roll child, depth
  | _, _, .unroll child _, depth => freeAbove child depth
  | _, _, .fold algebra tree _, depth => freeAbove algebra depth ++ freeAbove tree depth
  | _, _, .lam body, depth | _, _, .tabulate body, depth | _, _, .superpose _ body, depth
  | _, _, .mem _ body, depth => freeAbove body (depth + 1)
  | _, _, .memRec _ _ _ body, depth => freeAbove body (depth + 2)
  | _, _, .valueSumCases scrutinee left right, depth
  | _, _, .sumCases scrutinee left right, depth =>
      freeAbove scrutinee depth ++ freeAbove left (depth + 1) ++ freeAbove right (depth + 1)
  | _, _, .ite condition left right, depth
  | _, _, .scatterAdd _ condition left right, depth =>
      freeAbove condition depth ++ freeAbove left depth ++ freeAbove right depth
  | _, _, .fix initial body, depth => freeAbove initial depth ++ freeAbove body (depth + 2)
  | _, _, .rankFix _ _ initial body, depth =>
      freeAbove initial depth ++ freeAbove body (depth + 2)
  | _, _, .foldM initial step rows, depth =>
      freeAbove initial depth ++ freeAbove step (depth + 2) ++ freeAbove rows depth
  | _, _, .bind source body, depth | _, _, .vmap source body, depth =>
      freeAbove source depth ++ freeAbove body (depth + 1)

/-- Insert a position into an ascending list without repeats. -/
def insertPosition (position : Nat) : List Nat → List Nat
  | [] => [position]
  | next :: rest =>
      if position < next then position :: next :: rest
      else if position = next then next :: rest
      else next :: insertPosition position rest

/-- The locals a site body captures: its free variables beneath `depth`
parameters that are locals, in ascending position. -/
def capturedPositions {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (body : Syntax.Core.Phrase context judgment) (depth : Nat) (locals : Syntax.Core.Ctx) :
    List Nat :=
  (freeAbove body depth).foldr
    (fun position found =>
      if position < locals.length then insertPosition position found else found)
    []

/-- A site the compiler finds: its key, the types of the locals it captures and
their positions where it stands, its body as a phrase of some context, and
whether the body is total. -/
structure Found where
  key : Records.Key
  captures : Syntax.Core.Ctx
  positions : List Nat
  body : (context : Syntax.Core.Ctx) × (judgment : Syntax.Core.Judgment) × Syntax.Core.Phrase context judgment
  total : Bool

/-- The site a `lam` or `thunk` makes, capturing its free locals. -/
def Found.make {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment} (key : Records.Key)
    (body : Syntax.Core.Phrase context judgment) (depth : Nat) (locals : Syntax.Core.Ctx) : Found :=
  let positions := capturedPositions body depth locals
  { key,
    captures := positions.filterMap fun position => locals[position]?,
    positions,
    body := ⟨context, judgment, body⟩,
    total := Translate.total body }

structure BodyAnalysis where
  calls : Unit → List Records.Key
  sites : Syntax.Core.Ctx → Except Records.Refusal (List Found)
  size : (Records.Key → Nat) → Nat

structure PhraseAnalysis where
  betaExhausted : Unit → Bool := fun _ => false
  calls : Unit → List Records.Key := fun _ => []
  sites : Syntax.Core.Ctx → Except Records.Refusal (List Found) := fun _ => pure []
  algebraSites : Syntax.Core.Ctx → Except Records.Refusal (List Found) :=
    fun _ => throw (.unsupported "a fold algebra that is not one lambda per sort")
  size : (Records.Key → Nat) → Nat := fun _ => 1
  algebraSize : (Records.Key → Nat) → Nat := fun _ => 1
  lambdaBody : Option BodyAnalysis := none
  thunkBody : Option BodyAnalysis := none
  normalizedBody : Option BodyAnalysis := none
  head : Unit → Bool := fun _ => false
  forceHead : Unit → Bool := fun _ => false
  liftForceHead : Unit → Bool := fun _ => false
  failed : Unit → Bool := fun _ => false
  okTail : Unit → Bool := fun _ => false

namespace PhraseAnalysis

def unary (child : Unit → PhraseAnalysis) : PhraseAnalysis where
  betaExhausted := fun _ => (child ()).betaExhausted ()
  calls := fun _ => (child ()).calls ()
  sites := fun locals => (child ()).sites locals
  size := fun dispatch => (child ()).size dispatch + 1

def binary (left right : Unit → PhraseAnalysis) : PhraseAnalysis where
  betaExhausted := fun _ => (left ()).betaExhausted () || (right ()).betaExhausted ()
  calls := fun _ => (left ()).calls () ++ (right ()).calls ()
  sites := fun locals => do pure ((← (left ()).sites locals) ++ (← (right ()).sites locals))
  size := fun dispatch => (left ()).size dispatch + (right ()).size dispatch + 1

def ternary (first second third : Unit → PhraseAnalysis) : PhraseAnalysis where
  betaExhausted := fun _ => (first ()).betaExhausted () || (second ()).betaExhausted () || (third ()).betaExhausted ()
  calls := fun _ => (first ()).calls () ++ (second ()).calls () ++ (third ()).calls ()
  sites := fun locals => do
    pure
      ((← (first ()).sites locals) ++ (← (second ()).sites locals) ++ (← (third ()).sites locals))
  size := fun dispatch =>
    (first ()).size dispatch + (second ()).size dispatch + (third ()).size dispatch + 1

def branches (left right : Syntax.Type.Ty) (scrutinee first second : Unit → PhraseAnalysis) :
    PhraseAnalysis where
  betaExhausted := fun _ => (scrutinee ()).betaExhausted () || (first ()).betaExhausted () || (second ()).betaExhausted ()
  calls := fun _ => (scrutinee ()).calls () ++ (first ()).calls () ++ (second ()).calls ()
  sites := fun locals => do
    pure ((← (scrutinee ()).sites locals) ++
      (← (first ()).sites (left :: locals)) ++
      (← (second ()).sites (right :: locals)))
  size := fun dispatch =>
    (scrutinee ()).size dispatch + (first ()).size dispatch + (second ()).size dispatch + 1

end PhraseAnalysis

def analysisAlgebra
    (beta : {context : Syntax.Core.Ctx} → {ty : Syntax.Type.Ty} →
      Syntax.Core.Val context ty → Option PhraseAnalysis) :
    Syntax.Core.Phrase.LazyAlgebra (fun _ _ _ => PhraseAnalysis) where
  var := fun {_context} {_ty} x =>
    { head := fun _ =>
        match x with
        | .head => true
        | .tail _ => false }
  unit := fun {_context} => { algebraSites := fun _ => pure [] }
  atomEq := fun {_context} _k0 _k1 on_k0 on_k1 => PhraseAnalysis.binary on_k0 on_k1
  indexEq := fun {_context} {_shape} _k0 _k1 on_k0 on_k1 => PhraseAnalysis.binary on_k0 on_k1
  indexArith := fun {_context} {_n _m} _op _k0 _k1 on_k0 on_k1 => PhraseAnalysis.binary on_k0 on_k1
  literal := fun {_context} {_ty} _form _value => {}
  pair := fun {_context} {_left _right} _k0 _k1 on_k0 on_k1 =>
    { (PhraseAnalysis.binary on_k0 on_k1) with
      algebraSites := fun locals =>
        match (on_k0 ()).lambdaBody with
        | some body => do pure ((← body.sites locals) ++ (← (on_k1 ()).algebraSites locals))
        | none => throw (.unsupported "a fold algebra that is not one lambda per sort")
      algebraSize := fun dispatch =>
        match (on_k0 ()).lambdaBody with
        | some body => body.size dispatch + (on_k1 ()).algebraSize dispatch + 2
        | none => 1 }
  projectFirst := fun {_context} {_left _right} _k0 on_k0 => PhraseAnalysis.unary on_k0
  projectSecond := fun {_context} {_left _right} _k0 on_k0 => PhraseAnalysis.unary on_k0
  inl := fun {_context} {_left _right} _k0 on_k0 => PhraseAnalysis.unary on_k0
  inr := fun {_context} {_left _right} _k0 on_k0 => PhraseAnalysis.unary on_k0
  valueSumCases := fun {_context} {left right _result} _k0 _k1 _k2 on_k0 on_k1 on_k2 =>
    PhraseAnalysis.branches left right on_k0 on_k1 on_k2
  lam := fun {_context} {argument result} k0 on_k0 =>
    { betaExhausted := fun _ => (on_k0 ()).betaExhausted ()
      calls := fun _ => (on_k0 ()).calls ()
      sites := fun locals => do
        pure (Found.make (.arrow argument result) k0 1 locals ::
          (← (on_k0 ()).sites (argument :: locals)))
      size := fun _ => (freeAbove k0 1).length * 2 + 3
      algebraSites := fun locals => (on_k0 ()).sites (argument :: locals)
      algebraSize := fun dispatch => (on_k0 ()).size dispatch + 1
      lambdaBody := some
        { calls := fun _ => (on_k0 ()).calls ()
          sites := fun locals => (on_k0 ()).sites (argument :: locals)
          size := fun dispatch => (on_k0 ()).size dispatch } }
  app := fun {_context} {argument result} k0 k1 on_k0 on_k1 =>
    match beta (.app k0 k1) with
    | some reduced => reduced
    | none =>
      { betaExhausted := fun _ => (on_k0 ()).betaExhausted () || (on_k1 ()).betaExhausted ()
        calls := fun _ =>
          match (on_k0 ()).lambdaBody with
          | some _ => (on_k0 ()).calls () ++ (on_k1 ()).calls ()
          | none => .arrow argument result :: ((on_k0 ()).calls () ++ (on_k1 ()).calls ())
        sites := fun locals =>
          match (on_k0 ()).lambdaBody with
          | some body => do pure ((← body.sites locals) ++ (← (on_k1 ()).sites locals))
          | none => do pure ((← (on_k0 ()).sites locals) ++ (← (on_k1 ()).sites locals))
        size := fun dispatch =>
          match (on_k0 ()).lambdaBody with
          | some body => body.size dispatch + (on_k1 ()).size dispatch + 2
          | none =>
              (on_k0 ()).size dispatch +
                (on_k1 ()).size dispatch + dispatch (.arrow argument result) }

  ite := fun {_context} {_result} _k0 _k1 _k2 on_k0 on_k1 on_k2 =>
    PhraseAnalysis.ternary on_k0 on_k1 on_k2
  nullary := fun {_context} {_result} _op => {}
  unary := fun {_context} {_argument _result} _op _k0 on_k0 => PhraseAnalysis.unary on_k0
  binary := fun {_context} {_left _right _result} _op _k0 _k1 on_k0 on_k1 =>
    PhraseAnalysis.binary on_k0 on_k1
  reduce := fun {_context} {_shape _element} _op _numeric _k0 on_k0 => PhraseAnalysis.unary on_k0
  tabulate := fun {_context} {shape _element} _k0 on_k0 =>
    { (PhraseAnalysis.unary on_k0) with
      sites := fun locals => (on_k0 ()).sites (.index shape :: locals) }
  tensorIndex := fun {_context} {_shape _element} _k0 _k1 on_k0 on_k1 =>
    PhraseAnalysis.binary on_k0 on_k1
  dotGeneral := fun {_context} {_lhsShape _rhsShape _outShape _element} _spec _numeric _valid _k0 _k1 on_k0 on_k1 =>
    PhraseAnalysis.binary on_k0 on_k1
  scatterAdd := fun {_context} {_targetShape _updateShape _element} _numeric _k0 _k1 _k2 on_k0 on_k1 on_k2 =>
    PhraseAnalysis.ternary on_k0 on_k1 on_k2
  argsNil := fun {_context} => {}
  argsCons := fun {_context} {_ty _types} _k0 _k1 on_k0 on_k1 => PhraseAnalysis.binary on_k0 on_k1
  ret := fun {_context} {_result} _k0 on_k0 => PhraseAnalysis.unary on_k0
  prim := fun {_context} _primitive _k0 on_k0 => PhraseAnalysis.unary on_k0
  lift := fun {_context} {_result} _k0 on_k0 =>
    { (PhraseAnalysis.unary on_k0) with liftForceHead := fun _ => (on_k0 ()).forceHead () }
  bind := fun {_context} {first _result _left _right} _k0 _k1 on_k0 on_k1 =>
    let ordinarySites := fun locals => do
      pure ((← (on_k0 ()).sites locals) ++ (← (on_k1 ()).sites (first :: locals)))
    { betaExhausted := fun _ => (on_k0 ()).betaExhausted () || (on_k1 ()).betaExhausted ()
      calls := fun _ =>
        match (on_k0 ()).normalizedBody with
        | some body => if (on_k1 ()).okTail () then body.calls ()
            else (on_k0 ()).calls () ++ (on_k1 ()).calls ()
        | none => (on_k0 ()).calls () ++ (on_k1 ()).calls ()
      sites := fun locals =>
        match (on_k0 ()).normalizedBody with
        | some body => if (on_k1 ()).okTail () then body.sites locals else ordinarySites locals
        | none => ordinarySites locals
      size := fun dispatch =>
        match (on_k0 ()).normalizedBody with
        | some body =>
            if (on_k1 ()).okTail () then body.size dispatch + 8
            else (on_k0 ()).size dispatch + (on_k1 ()).size dispatch + 1
        | none => (on_k0 ()).size dispatch + (on_k1 ()).size dispatch + 1 }
  score := fun {_context} _k0 on_k0 => PhraseAnalysis.unary on_k0
  sumCases := fun {_context} {left right _result _grade} _k0 _k1 _k2 on_k0 on_k1 on_k2 =>
    { (PhraseAnalysis.branches left right on_k0 on_k1 on_k2) with
      okTail := fun _ =>
        if (on_k0 ()).head () then
          if (on_k1 ()).liftForceHead () then (on_k2 ()).failed () else false
        else false }
  superpose := fun {_context} {_index _result} _key _k0 on_k0 =>
    { (PhraseAnalysis.unary on_k0) with sites := fun _ => throw (.unsupported "superpose") }
  mem := fun {_context} {_key _result} _k _k0 on_k0 =>
    { (PhraseAnalysis.unary on_k0) with sites := fun _ => throw .memoFunction }
  memRec := fun _ _ _ _ _ on_body =>
    { (PhraseAnalysis.unary on_body) with sites := fun _ => throw (.unsupported "mem rec") }
  vmap := fun {_context} {_shape _argument _result _grade} _k0 _k1 on_k0 on_k1 =>
    { (PhraseAnalysis.binary on_k0 on_k1) with sites := fun _ => throw (.unsupported "vmap") }
  thunk := fun {_context} {grade result} k0 on_k0 =>
    { betaExhausted := fun _ => (on_k0 ()).betaExhausted ()
      calls := fun _ => (on_k0 ()).calls ()
      sites := fun locals => do
        pure (Found.make (.thunk grade result) k0 0 locals :: (← (on_k0 ()).sites locals))
      size := fun _ => (freeAbove k0 0).length * 2 + 3
      thunkBody := some
        { calls := fun _ => (on_k0 ()).calls ()
          sites := fun locals => (on_k0 ()).sites locals
          size := fun dispatch => (on_k0 ()).size dispatch } }
  force := fun {_context} {grade result} _k0 on_k0 =>
    { betaExhausted := fun _ => (on_k0 ()).betaExhausted ()
      calls := fun _ =>
        match (on_k0 ()).thunkBody with
        | some body => body.calls ()
        | none => .thunk grade result :: (on_k0 ()).calls ()
      sites := fun locals =>
        match (on_k0 ()).thunkBody with
        | some body => body.sites locals
        | none => (on_k0 ()).sites locals
      size := fun dispatch =>
        match (on_k0 ()).thunkBody with
        | some body => body.size dispatch
        | none => (on_k0 ()).size dispatch + dispatch (.thunk grade result)
      forceHead := fun _ => (on_k0 ()).head () }
  promote := fun {_context} {_result} _k0 on_k0 => PhraseAnalysis.unary on_k0
  fail := fun {_context} {_result} => { failed := fun _ => true }
  fix := fun {_context} {_state _result} _k0 _k1 on_k0 on_k1 =>
    { (PhraseAnalysis.binary on_k0 on_k1) with sites := fun _ => throw .recursion }
  rankFix := fun _ _ _ _ _ on_initial on_body =>
    { (PhraseAnalysis.binary on_initial on_body) with sites := fun _ => throw .recursion }
  foldM := fun {_context} {element state _grade} _k0 _k1 _k2 on_k0 on_k1 on_k2 =>
    { (PhraseAnalysis.ternary on_k0 on_k1 on_k2) with
      sites := fun locals => do
        pure ((← (on_k0 ()).sites locals) ++
          (← (on_k1 ()).sites (element :: state :: locals)) ++ (← (on_k2 ()).sites locals)) }
  normalizeTotal := fun {_context} {_result} _k0 on_k0 =>
    { (PhraseAnalysis.unary on_k0) with
      sites := fun _ => throw (.unsupported "normalizeTotal")
      normalizedBody := some
        { calls := fun _ => (on_k0 ()).calls ()
          sites := fun locals => (on_k0 ()).sites locals
          size := fun dispatch => (on_k0 ()).size dispatch } }
  roll := fun {_context} {_children _fields _sort} _k0 on_k0 => PhraseAnalysis.unary on_k0
  unroll := fun {_context} {_children _fields _sort _layer} _k0 _proof on_k0 =>
    PhraseAnalysis.unary on_k0
  fold := fun {_context} {_children _fields _results _sort _result} _k0 _k1 _proof on_k0 on_k1 =>
    { betaExhausted := fun _ => (on_k0 ()).betaExhausted () || (on_k1 ()).betaExhausted ()
      calls := fun _ => (on_k0 ()).calls () ++ (on_k1 ()).calls ()
      sites := fun locals => do
        pure ((← (on_k0 ()).algebraSites locals) ++ (← (on_k1 ()).sites locals))
      size := fun dispatch => (on_k0 ()).algebraSize dispatch + (on_k1 ()).size dispatch + 1 }

def betaAnalysisAt : Nat → {context : Syntax.Core.Ctx} → {judgment : Syntax.Core.Judgment} →
    Syntax.Core.Phrase context judgment → PhraseAnalysis
  | 0, _, _, phrase =>
      Syntax.Core.Phrase.walkLazy (analysisAlgebra fun value =>
        (Translate.beta? value).map fun _ =>
          { betaExhausted := fun _ => true, sites := fun _ => throw .betaLimit,
            algebraSites := fun _ => throw .betaLimit }) phrase
  | fuel + 1, _, _, phrase =>
      Syntax.Core.Phrase.walkLazy (analysisAlgebra fun value =>
        (Translate.beta? value).map (betaAnalysisAt fuel)) phrase

def analysisOf (beta : Bool) {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : PhraseAnalysis :=
  if beta then betaAnalysisAt phrase.size phrase
  else Syntax.Core.Phrase.walkLazy (analysisAlgebra fun _ => none) phrase

def sitesOf {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) :
    Syntax.Core.Ctx → Except Records.Refusal (List Found) :=
  (analysisOf false phrase).sites

mutual
/-- The keys a type holds outside every other key. -/
def keysIn : Syntax.Type.Ty → List Records.Key
  | .product left right | .sum left right => keysIn left ++ keysIn right
  | .arrow argument result => [.arrow argument result]
  | .tensor _ element => keysIn element
  | .thunk grade result => [.thunk grade result]
  | .data _ fields _ => keysInFields fields
  | .unit | .bool | .atom | .nat | .real _ | .index _ => []
/-- The keys a declaration's fields hold outside every other key. -/
def keysInFields :
    {children : Syntax.Type.Children} → Syntax.Type.Fields children → List Records.Key
  | _, .nil => []
  | _, .cons head tail => keysInFieldList head ++ keysInFields tail
/-- The keys a sort's constructor fields hold outside every other key. -/
def keysInFieldList : {ctors : List (List Nat)} → Syntax.Type.FieldList ctors → List Records.Key
  | _, .nil => []
  | _, .cons field tail => keysIn field ++ keysInFieldList tail
end

/-- A key's depth in an acyclic graph within a bound: one above its deepest
successor's, and zero without successors. A cycle exhausts the bound. -/
def depthWithin (edges : Records.Key → List Records.Key) : Nat → Records.Key → Option Nat
  | 0, _ => none
  | bound + 1, key =>
      (edges key).foldl (fun deepest next => do
          let found ← deepest
          let below ← depthWithin edges bound next
          pure (max found (below + 1))) (some 0)

/-- Group sites by key, keys in order of first appearance and sites in source
order. -/
def groupSites (sites : List Found) : List (Records.Key × List Found) :=
  sites.foldl
    (fun groups site =>
      if groups.any (·.1 == site.key) then
        groups.map fun group => if group.1 == site.key then (group.1, group.2 ++ [site]) else group
      else groups ++ [(site.key, [site])])
    []

def estimate (dispatch : Records.Key → Nat) {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment) : Nat :=
  (analysisOf false phrase).size dispatch

/-- Each key's dispatch size after `rounds` rounds: one case node per site
beyond the first, and each site's estimated body with its payload reads. -/
def dispatchSizesWith (beta : Bool) (groups : List (Records.Key × List Found)) : Nat → Records.Key → Nat
  | 0, _ => 0
  | rounds + 1, key =>
      match groups.lookup key with
      | some sites =>
          sites.foldl
            (fun total site =>
              total +
                (analysisOf beta site.body.2.2).size (dispatchSizesWith beta groups rounds) +
                2 * site.captures.length +
                1)
            (sites.length - 1)
      | none => 0

/-- What the compiler finds in a program: its sites in source order, a plan
for their records, and the estimated size of the translation. -/
structure Analysis where
  sites : List Found
  plan : Plan
  estimate : Nat

/-- The compiler. It finds a program's sites and their captures, lays out each
key's sites, ranks the keys by what their sites capture, and estimates the
translated size, or names why it refuses the program. Its output is untrusted:
a derivation of `Translates` checks it. -/
def analyzeWith (beta : Bool) {Γ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (program : Syntax.Core.Code Γ grade result) : Except Records.Refusal Analysis := do
  unless Γ.all Records.closureFree && Records.closureFree result do throw .functionBoundary
  let summary := analysisOf beta program
  if summary.betaExhausted () then throw .betaLimit
  let sites ← summary.sites []
  for site in sites do
    if (analysisOf beta site.body.2.2).betaExhausted () then throw .betaLimit
  if let some site := sites.find? (!·.total) then throw (.partialSite site.key)
  let groups := groupSites sites
  let keys := groups.map (·.1)
  let captureEdges : Records.Key → List Records.Key := fun key =>
    ((groups.lookup key).getD []).flatMap fun site => site.captures.flatMap keysIn
  let callEdges : Records.Key → List Records.Key := fun key =>
    ((groups.lookup key).getD []).flatMap fun site => (analysisOf beta site.body.2.2).calls ()
  let bound := keys.length + 1
  let mut ranks : List (Records.Key × Nat) := []
  for key in keys do
    match depthWithin captureEdges bound key with
    | some rank => ranks := ranks ++ [(key, rank)]
    | none => throw (.recursiveClosure key)
  for key in keys do
    if (depthWithin callEdges bound key).isNone then throw (.dispatchCycle key)
  let layouts := groups.filterMap fun group =>
    (Records.Layout.ofList (group.2.map (·.captures))).map (group.1, ·)
  let size := summary.size (dispatchSizesWith beta groups bound)
  if Records.growthBudget program.size < size then throw (.dispatchGrowth program.size size)
  pure { sites, plan := ⟨layouts, ranks⟩, estimate := size }

def analyze {Γ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (program : Syntax.Core.Code Γ grade result) : Except Records.Refusal Analysis :=
  match analyzeWith false program with
  | .error (.dispatchCycle _) => analyzeWith true program
  | result => result

/-- The plan the compiler finds for a program, if it accepts it. -/
def planOf {Γ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (program : Syntax.Core.Code Γ grade result) : Option Plan :=
  (analyze program).toOption.map Analysis.plan

/-- The reason the compiler refuses a program, if it does. -/
def refusalOf {Γ : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (program : Syntax.Core.Code Γ grade result) : Option Records.Refusal :=
  match analyze program with
  | .error refusal => some refusal
  | .ok _ => none

end RePPL.Ch.Defun.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
