import RePPL.Ag.Answer
import RePPL.Ag.Value
import RePPL.Ag.Table
import RePPL.Ch.Semantics.Build
import RePPL.Ch.Finite.View
import RePPL.Ch.Finite.Sound
import RePPL.Ch.Finite.Quote
import RePPL.Ch.Finite.Integral
import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Continuous.Laws
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag

open Problib.Measure Problib.Probability Problib.Real
open RePPL.Ch RePPL.Ch.Semantics

/-- The evaluator's certificate for a closed program: the term evaluator's table
and the evaluation that computed it. Its weights and its reals are exact terms,
so a Gaussian score or a softmax weighs as the real it is
(`Finite.table?`). A program that binds or returns a function of a real is
tabulated when the function makes no comparison; one that compares has no
table.
`FiniteTable.sound` states what it certifies: every interpretation of the
program is the measure the table represents. The evaluator supports pure
functions, lexical capture, and applications. -/
def FiniteTable {grade : Grade} {result : Ty} (source : Ch.Code [] grade result) :=
  { table : Finite.Table (result.denote Finite.base) // Finite.Out source () table }

/-- Term tables compare their values by the carriers' own equality. A real is
a term, and two terms are equal when they are the same term. -/
instance termBoolDecidableEq : DecidableEq (Ty.bool.denote Finite.base) :=
  inferInstanceAs (DecidableEq Bool)

instance termRealDecidableEq : DecidableEq (Ty.real.denote Finite.base) :=
  inferInstanceAs (DecidableEq Finite.Term)

instance termAtomDecidableEq : DecidableEq (Ty.atom.denote Finite.base) :=
  inferInstanceAs (DecidableEq String)

/-- A type as the surface writes it. -/
def tyName : Ty → String
  | .unit => "Unit"
  | .bool => "𝔹"
  | .atom => "String"
  | .nat => "ℕ"
  | .real => "ℝ"
  | .nnreal => "ℝ≥0"
  | .positive => "ℝ>0"
  | .unitInterval => "𝕀"
  | .index shape => s!"Fin {shape}"
  | .product left right => s!"({tyName left} × {tyName right})"
  | .sum left right => s!"({tyName left} ⊕ {tyName right})"
  | .arrow argument result => s!"({tyName argument} → {tyName result})"
  | .tensor shape element => s!"{tyName element}^{shape}"
  | .list element => s!"List {tyName element}"
  | .thunk .prob result => s!"Prob {tyName result}"
  | .thunk .sfin result => s!"Measure {tyName result}"

/-- The first value a program binds, returns, cases on or maps over that the
term evaluator cannot trust: its type holds a function whose argument type the
checker cannot enumerate, such as a function of a real, and the value compares
or takes a function argument (`Phrase.comparisonFree` fails). -/
def untabular? : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Option Ty
  | _, _, .ret (result := result) value =>
      if Finite.tabular result || value.comparisonFree then none else some result
  | _, _, .lift body => untabular? body
  | _, _, .bind source continuation => (untabular? source).or (untabular? continuation)
  | _, _, .normalize body => untabular? body
  | _, _, .sumCases (left := left) (right := right) scrutinee onLeft onRight =>
      if Finite.tabular (.sum left right) || scrutinee.comparisonFree then
        (untabular? onLeft).or (untabular? onRight)
      else some (.sum left right)
  | _, _, .superpose _ body => untabular? body
  | _, _, .vmap (shape := shape) (argument := argument) values body =>
      if Finite.tabular (.tensor shape argument) || values.comparisonFree then untabular? body
      else some (.tensor shape argument)
  | _, _, _ => none

/-- The refusal for a value the evaluator cannot trust, naming its type. -/
def untrustedRefusal (ty : Ty) : String :=
  s!"the term evaluator does not tabulate a program that binds a function of ℝ that \
    compares or takes a function, and this one binds a value of type {tyName ty}"

/-- Why the term evaluator refuses a program, in one line. A program that binds
a function of a real that compares names the type of that binder. -/
def exactRefusal {grade : Grade} {result : Ty} (source : Ch.Code [] grade result) : String :=
  match untabular? source with
  | some ty => untrustedRefusal ty
  | none => "the term evaluator refuses this program: it calls a construct outside the finite \
      fragment, or a comparison it makes does not decide"

/-- Obtain a closed table and its evidence from the term evaluator. -/
def reflectFinite {grade : Grade} {result : Ty} (code : Ch.Code [] grade result) :
    Except String (FiniteTable code) :=
  match equation : (Finite.table? code () : Option _) with
  | none => .error (exactRefusal code)
  | some table => .ok ⟨table, equation⟩

/-- A closed program denotes the table the term evaluator computes for it, at
either grade. -/
def finiteMeasureSubject (grade : Grade) (result : Ty) :
    Subject (Finite.Table (result.denote Finite.base)) where
  Source := Ch.Code [] grade result
  denotes source target := Finite.Out source () target
  functional left right := Option.some.inj (left.symm.trans right)

/-- The one input of a closed program: the unit space names the empty
environment. -/
@[trust_claim] def closedInput : Unit → Env base [] := fun _ => ()

@[trust_claim] theorem closedInput_measurable :
    MeasurableMap (Space.discrete Unit) FirstOrderContext.nil.space closedInput :=
  MeasurableMap.constant (Space.discrete Unit) (Space.discrete Unit) ()

/-- A closed program's law read as its kernel from the one-point space: the
family view at the empty environment. A closed answer asks its request about
the program's law through this view. -/
@[trust_claim] noncomputable abbrev closedView {result : Ty} (resultType : FirstOrder result) :
    LawFamily (HigherOrder.environment []) (HigherOrder.space result) →
      Kernel (Space.discrete Unit) resultType.space :=
  Continuous.familyView (Space.discrete Unit) FirstOrderContext.nil resultType closedInput
    closedInput_measurable

/-! ### Exact tables

The term evaluator computes a closed program's law as a table whose weights,
and whose reals, are exact terms. Every finite answer reads that table, so a
Gaussian score or a softmax answers as the real it is.
-/

/-- The evaluator's certificate for a closed program over exact reals: the
table of terms and the evaluation that computed it. -/
def ExactTable {grade : Grade} {result : Ty} (source : Ch.Code [] grade result) :=
  { table : Finite.Table (result.denote Finite.base) // Finite.Out source () table }

/-- A closed program's exact table is its kernel: every interpretation of the
program is the measure the table's terms denote. -/
@[trust_claim] theorem ExactTable.sound {grade : Grade} {result : Ty} {source : Code [] grade result}
    (table : ExactTable source) {environment : FirstOrderContext []}
    {resultType : FirstOrder result}
    (interpretation : Interpretation environment resultType source) :
    ⟦interpretation⟧ () = Finite.embedTable resultType table.val :=
  Finite.sound interpretation table.property

/-- A closed `normalize model` has an interpretation when the model is
buildable and the term evaluator decides its total positive. -/
@[trust_claim] theorem normalizedInterpreted {result : Ty} (model : ⊢ Measure result)
    (resultType : FirstOrder result) (buildable : Semantics.Buildable model := by rfl)
    (positive : ((Finite.table? model ()).bind fun table => table.total.positive?) = some true := by
      decide +kernel) :
    Nonempty (Interpretation FirstOrderContext.nil resultType (.normalize model)) := by
  cases equation : (Finite.table? model () : Option _) with
  | none => rw [equation] at positive; cases positive
  | some table =>
      rw [equation] at positive
      let interpretation :=
        Interpretation.ofBuildable FirstOrderContext.nil resultType model buildable
      exact ⟨interpretation.normalize fun _ => Finite.normalizable interpretation equation
        ((Finite.NNTerm.positive?_sound positive).mp rfl)⟩

/-- Obtain a closed program's exact table from the finite evaluator. -/
def reflectExact {grade : Grade} {result : Ty} (code : Ch.Code [] grade result) :
    Except String (ExactTable code) :=
  match equation : (Finite.table? code () : Option _) with
  | none => .error (exactRefusal code)
  | some table => .ok ⟨table, equation⟩

/-! ### Scalar delivery -/

/-- Scalar delivery over exact reals: closed Church value code that the term
evaluator runs, every comparison deciding, to the witness. -/
@[implicit_reducible] def exactScalarInterface : Interface Finite.NNTerm where
  Exhibit := ⊢ ℝ≥0
  realizes code witness := Finite.value? code = some witness

/-- Delivered code means its witness's real on the semantic base. -/
@[trust_claim] theorem exactScalar_denote {code : ⊢ ℝ≥0} {witness : Finite.NNTerm}
    (realization : Realizes exactScalarInterface code witness) :
    ∃ pure : Pure code, code.eval Semantics.base pure () = witness.denote :=
  Finite.value?_embed .nnreal realization

/-- A nonnegative term delivered as code: its quotation, and the value the
term evaluator runs it to, which names the same real. -/
structure Delivered (term : Finite.NNTerm) where
  code : ⊢ ℝ≥0
  value : Finite.NNTerm
  runs : Finite.value? code = some value
  same : value.denote = term.denote

/-- A rational literal delivered as its literal code, with no decision, so a
literal symbolic in host parameters delivers. -/
@[trust_claim] def Delivered.ofRational {term : Finite.NNTerm} {value : NNRat}
    (found : term.rational? = some value) : Delivered term where
  code := .nnrat value
  value := Finite.NNTerm.ofNNRat value
  runs := rfl
  same := congrArg Finite.NNTerm.denote (Finite.NNTerm.rational?_spec found).symm

/-- Deliver a rational literal as its literal, and quote any other
nonnegative term and run the quotation. -/
@[trust_claim] def deliver? (term : Finite.NNTerm) : Except String (Delivered term) :=
  match found : term.rational? with
  | some _ => .ok (Delivered.ofRational found)
  | none =>
      match quoted : (Finite.quoteNN? term.val : Option (⊢ ℝ≥0)) with
      | none => .error s!"the answer {term.val.render} has no quotation as Church code"
      | some code =>
          match ran : Finite.value? code with
          | none =>
              .error s!"the term evaluator does not run the quotation of {term.val.render}"
          | some value => .ok {
              code, value, runs := ran
              same := by
                obtain ⟨pure, ranDenote⟩ := Finite.value?_embed .nnreal ran
                obtain ⟨_, quotedDenote⟩ := Finite.quoteNN?_denote term quoted
                exact ranDenote.symm.trans (quotedDenote ()) }

/-! ### Mass and integral -/

/-- Request the exact total mass of a closed kernel, delivered as scalar code
whose value is a nonnegative term. -/
@[implicit_reducible, trust_claim] def massRequest {result : Ty} (resultType : FirstOrder result) :
    Request (Kernel (Space.discrete Unit) resultType.space) :=
  request exactScalarInterface fun kernel witness =>
    kernel () Set.univ = ENNReal.finite witness.denote

/-- An integrand over exact values for the real integrands `Integrates`
names, which the constructors below name one at a time. At a term value it may
give an exact weight, which each named integrand agrees with at the value's
real. An integral answers where every value of the table has a weight. The
index is a predicate, so code that carries an integrand never computes a real
function. -/
structure ExactIntegrand {result : Ty} (resultType : FirstOrder result)
    (Integrates : (result.denote Semantics.base → ENNReal) → Prop) where
  weight? : result.denote Finite.base → Option Finite.NNTerm
  agrees : ∀ {real}, Integrates real → ∀ {value weight}, weight? value = some weight →
    real (Finite.embed resultType value) = ENNReal.finite weight.denote

/-- The constant one, whose integral is the mass. -/
@[trust_claim] def ExactIntegrand.one {result : Ty} (resultType : FirstOrder result) :
    ExactIntegrand resultType (· = fun _ => ENNReal.one) where
  weight? _ := some Finite.NNTerm.one
  agrees := by
    intro _ named _ _ found
    subst named; cases found
    exact (congrArg ENNReal.finite Finite.NNTerm.denote_one).symm

/-- A Boolean integrand of rational weights. -/
@[trust_claim] def ExactIntegrand.bool (weight : Bool → NNRat) :
    ExactIntegrand .bool (· = fun value => (weight value).toENNReal) where
  weight? value := some (Finite.NNTerm.ofNNRat (weight value))
  agrees := by intro _ named _ _ found; subst named; cases found; rfl

/-- The nonnegative real itself as its integrand. -/
@[trust_claim] def ExactIntegrand.nnreal : ExactIntegrand .nnreal (· = ENNReal.finite) where
  weight? value := some value
  agrees := by intro _ named _ _ found; subst named; cases found; rfl

/-- The real integrand of a rational function: its weight at a rational point,
and zero off the rationals. -/
noncomputable def rationalIntegrand (weight : Rat → NNRat) (point : Ty.real.denote Semantics.base) :
    ENNReal :=
  open Classical in
  if found : ∃ rational, point = Construction.Dedekind.selection.ofRat rational then
    (weight (Classical.choose found)).toENNReal
  else ENNReal.zero

@[trust_claim] theorem rationalIntegrand_ofRat (weight : Rat → NNRat) (rational : Rat) :
    rationalIntegrand weight (Construction.Dedekind.selection.ofRat rational) =
      (weight rational).toENNReal := by
  have found : ∃ other, Construction.Dedekind.selection.ofRat rational =
      Construction.Dedekind.selection.ofRat other := ⟨rational, rfl⟩
  unfold rationalIntegrand
  rw [dite_eq_left_of_eq_true (eq_true found)]
  exact congrArg (fun value => (weight value).toENNReal)
    (Construction.Dedekind.ofRat_injective (Classical.choose_spec found)).symm

/-- A rational function of a real, weighted at the rational literals. -/
@[trust_claim] def ExactIntegrand.ofRational (weight : Rat → NNRat) :
    ExactIntegrand .real (· = rationalIntegrand weight) where
  weight? value := match value with
    | .rat rational => some (Finite.NNTerm.ofNNRat (weight rational))
    | _ => none
  agrees := by
    intro _ named value _ found
    subst named
    cases value with
    | rat rational =>
        cases found
        exact rationalIntegrand_ofRat weight rational
    | _ => cases found

/-- The exact integral of a table, where every value has a weight. -/
def integral? {α : Type} (table : Finite.Table α) (weight? : α → Option Finite.NNTerm) :
    Option Finite.NNTerm :=
  if (table.weights.all fun row => (weight? row.1).isSome) then
    some (table.integral fun value => (weight? value).getD Finite.NNTerm.zero)
  else none

/-- Request the exact Lebesgue integral of an integrand against a closed
kernel, delivered as scalar code whose value is a nonnegative term. -/
@[implicit_reducible, trust_claim] def integralRequest {result : Ty} (resultType : FirstOrder result)
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop}
    (_integrand : ExactIntegrand resultType Integrates) :
    Request (Kernel (Space.discrete Unit) resultType.space) :=
  request exactScalarInterface fun kernel witness =>
    ∀ real, Integrates real → lintegral (kernel ()) real = ENNReal.finite witness.denote

/-- Integrate an integrand against a closed program's exact table, delivering
the integral's term as code. The source needs only some interpretation, which
`ofBuildable` gives a buildable one. It is a proposition, so reading the
exhibit never builds it. -/
@[trust_claim] def exactIntegrate {grade : Grade} {result : Ty} (source : Ch.Code [] grade result)
    {table : Finite.Table (result.denote Finite.base)} (out : Finite.Out source () table)
    {resultType : FirstOrder result}
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop}
    (integrand : ExactIntegrand resultType Integrates) {total : Finite.NNTerm}
    (weighed : integral? table integrand.weight? = some total) (delivered : Delivered total)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source)) :
    Answer (churchLawSubject [] grade result)
      ((integralRequest resultType integrand).pullback (closedView resultType)) source :=
  { exhibit := delivered.code
    ledger := .nil
    holds := interpreted.elim fun interpretation =>
      Continuous.law_holds_of interpretation ⟨delivered.value, (by
          intro real named
          show lintegral (⟦interpretation⟧ ()) real = _
          have kernel : ⟦interpretation⟧ () = Finite.embedTable resultType table :=
            Finite.sound interpretation out
          unfold integral? at weighed
          split at weighed
          · rename_i every
            cases weighed
            rw [kernel, Finite.embedTable, delivered.same]
            refine Finite.Table.lintegral_toMeasure_map_integral _ _ _ _
              (fun row _ => resultType.singleton_measurable _) _ fun row member => ?_
            obtain ⟨weight, found⟩ := Option.isSome_iff_exists.mp
              (List.all_eq_true.mp every row member)
            rw [found]
            exact integrand.agrees named found
          · cases weighed),
        delivered.runs⟩ }

/-- A closed program's total mass from its exact table, delivered as code. Zero
mass is a valid answer. -/
@[trust_claim] def exactMass {grade : Grade} {result : Ty} (source : Ch.Code [] grade result)
    {table : Finite.Table (result.denote Finite.base)} (out : Finite.Out source () table)
    (resultType : FirstOrder result) (delivered : Delivered table.total)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source)) :
    Answer (churchLawSubject [] grade result)
      ((massRequest resultType).pullback (closedView resultType)) source :=
  { exhibit := delivered.code
    ledger := .nil
    holds := interpreted.elim fun interpretation =>
      Continuous.law_holds_of interpretation ⟨delivered.value, by
          show ⟦interpretation⟧ () Set.univ = _
          have kernel : ⟦interpretation⟧ () = Finite.embedTable resultType table :=
            Finite.sound interpretation out
          rw [kernel, Finite.embedTable, Finite.Table.toMeasure_univ,
            Finite.Table.total_map, delivered.same],
        delivered.runs⟩ }

/-! ### What a finite answer states

Each statement below is about the program's kernel, under every interpretation
of it. The table is the certificate the evaluator computed, and soundness
carries each of its terms to the real it denotes.
-/

/-- A closed program's certificate is its kernel: every interpretation of the
program is the measure the table's terms denote. -/
@[trust_claim] theorem FiniteTable.sound {grade : Grade} {result : Ty} {source : Code [] grade result}
    (table : FiniteTable source) {environment : FirstOrderContext []}
    {resultType : FirstOrder result}
    (interpretation : Interpretation environment resultType source) :
    ⟦interpretation⟧ () = Finite.embedTable resultType table.val :=
  Finite.sound interpretation table.property

/-- A closed source whose table's total is decided positive is ready to
normalize: at its one input the kernel is the table's measure, which is
positive and finite. -/
@[trust_claim] theorem FiniteTable.normalizeReady {result : Ty} {source : ⊢ Measure result}
    {resultType : FirstOrder result}
    (interpretation : Interpretation FirstOrderContext.nil resultType source)
    (table : FiniteTable source) (positive : table.val.total.positive? = some true) :
    interpretation.meaning.NormalizeReady := fun _ =>
  Finite.normalizable interpretation table.property
    ((Finite.NNTerm.positive?_sound positive).mp rfl)

/-- The kernel weighs a measurable region by the total weight of the rows a
decision places in it: the term `weightWhere` sums. -/
@[trust_claim] theorem FiniteTable.region {grade : Grade} {result : Ty} {source : Code [] grade result}
    (table : FiniteTable source) {environment : FirstOrderContext []}
    {resultType : FirstOrder result} (interpretation : Interpretation environment resultType source)
    {region : Set (result.denote Semantics.base)}
    (measurable : resultType.space.Measurable region)
    (holds : result.denote Finite.base → Bool)
    (agree : ∀ row ∈ table.val.weights,
      region (Finite.embed resultType row.1) ↔ holds row.1 = true) :
    ⟦interpretation⟧ () region = ENNReal.finite (table.val.weightWhere holds).denote := by
  rw [table.sound interpretation, Finite.embedTable]
  exact Finite.Table.toMeasure_map_weightWhere _ _ _ measurable holds agree

/-- Derive an exact integral from the source's exact table. A program the term
evaluator refuses is refused, in one line. -/
@[trust_claim] def deriveIntegral {grade : Grade} {result : Ty} (source : Ch.Code [] grade result)
    {resultType : FirstOrder result}
    {Integrates : (result.denote Semantics.base → ENNReal) → Prop}
    (integrand : ExactIntegrand resultType Integrates)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source) := by
      first
        | exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable RePPL.Ch.Semantics.FirstOrderContext.nil _ _⟩
        | exact RePPL.Ag.normalizedInterpreted _ _) :
    Except String
      (Answer (churchLawSubject [] grade result)
      ((integralRequest resultType integrand).pullback (closedView resultType)) source) :=
  match equation : (Finite.table? source () : Option _) with
  | none => .error (exactRefusal source)
  | some table =>
      match weighed : integral? table integrand.weight? with
      | none => .error "the integrand gives no exact weight at a value of the table"
      | some total => do
          let delivered ← deliver? total
          return exactIntegrate source equation integrand weighed delivered interpreted

/-- Derive a source's exact mass, including a valid zero result. -/
@[trust_claim] def deriveMass {grade : Grade} {result : Ty} (source : Ch.Code [] grade result)
    (resultType : FirstOrder result := by first_order)
    (interpreted : Nonempty (Interpretation FirstOrderContext.nil resultType source) := by
      first
        | exact ⟨RePPL.Ch.Semantics.Interpretation.ofBuildable RePPL.Ch.Semantics.FirstOrderContext.nil _ _⟩
        | exact RePPL.Ag.normalizedInterpreted _ _) :
    Except String (Answer (churchLawSubject [] grade result)
      ((massRequest resultType).pullback (closedView resultType)) source) :=
  match equation : (Finite.table? source () : Option _) with
  | none => .error (exactRefusal source)
  | some table => do
      let delivered ← deliver? table.total
      return exactMass source equation resultType delivered interpreted

end RePPL.Ag
