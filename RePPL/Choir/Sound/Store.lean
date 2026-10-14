import RePPL.Choir.Sound.Measure
import Trust.Claim

/-! Runs of emitted operations over stores.

Sequencing a block, the quiet operations on which the probabilistic and the
deterministic evaluator agree, reading one level back as a measure, the store
a code operation writes its answers into, and sequencing a bind's continuation
after its source.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open Problib.Probability

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-! ### Sequencing

A block is run left to right, and the counter advances by the levels the prefix
spent. This is the one fact every constructor with more than one subphrase
needs, because `emit` concatenates its children's operations. -/

theorem evalOps_append : (left right : List Op) → (store middle : Store) →
    (next : Nat) → evalOps store next left = some middle →
    evalOps store next (left ++ right) = evalOps middle (next + Op.levelsOf left) right
  | [], _, store, middle, next, ran => by
      simp only [evalOps, Option.some.injEq] at ran
      subst ran
      simp only [List.nil_append, Op.levelsOf, Nat.add_zero]
  | op :: rest, right, store, middle, next, ran => by
      rw [evalOps] at ran
      match found : evalOp store next op with
      | none => rw [found] at ran; simp at ran
      | some entry =>
          rw [found] at ran
          simp only [Option.bind_some] at ran
          rw [List.cons_append, evalOps, found, Option.bind_some,
            evalOps_append rest right _ middle _ ran, Op.levelsOf, Nat.add_assoc]

/-- A store read is the entry read at that level. `evalRegion` hands back a raw
entry and `Store.read` checks the type, so the two have to be the same check. -/
theorem read_eq_bind (store : Store) (level : Nat) (ty : Ty) :
    store.read level ty = (store level).bind fun entry => entry.read ty := by
  simp only [Store.read, Entry.read]
  cases store level <;> rfl

/-- A binder extends the agreement. The block argument takes a level above
everything the scope names, so the outer variables read back unchanged and the
new one reads back as the value the binder bound. -/
theorem agrees_cons {context : Ctx} {ty : Ty} {scope : List Nat}
    {environment : Env Finite.base context} {store : Store} {level : Nat}
    {stored : Value ty} {semantic : ty.denote Finite.base}
    (long : context.length ≤ scope.length)
    (fresh : ∀ other ∈ scope, other < level)
    (agrees : Agrees scope environment store)
    (related : Related ty stored semantic) :
    Agrees (context := ty :: context) (level :: scope) (semantic, environment)
      (store.set level ⟨ty, stored⟩) := by
  intro other bound
  match bound with
  | .head => exact ⟨stored, Store.read_set_self _ _ _ _, related⟩
  | .tail inner =>
      obtain ⟨carried, read, outerRelated⟩ := agrees inner
      refine ⟨carried, ?_, outerRelated⟩
      have inRange : varIndex inner < scope.length :=
        Nat.lt_of_lt_of_le (varIndex_lt inner) long
      have below : scope.getD (varIndex inner) 0 < level := by
        refine fresh _ ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange]
        exact List.getElem_mem inRange
      rw [show varIndex (Var.tail inner) = varIndex inner + 1 from rfl,
        List.getD_cons_succ,
        Store.read_set_other _ _ _ _ _ (Nat.ne_of_lt below)]
      exact read

/-- An exact literal survives the IR's attributes. The lowering writes a
numerator and a denominator and the reader rebuilds the rational from them.
Nothing in the IR rounds, and this is that statement. The literal becomes a
double only in the writer's container. -/
theorem rational?_rational (value : Rat) : rational? (rational value) = some value := by
  simp [rational?, rational, attribute?, Attr.int?, Int.toNat_natCast,
    Rat.mkRat_self, value.den_nz]

/-- A tensor literal's rational entry survives the attribute table the same way. -/
theorem rational?_rationalAttr (value : Rat) : (rationalAttr value).rational? = some value := by
  simp [Attr.rational?, rationalAttr, Int.toNat_natCast, Rat.mkRat_self, value.den_nz]


/-- A successful read pins the entry, not just its value. The projections need
this, because `evalOp` reads their operand's raw entry to see that it is a pair
before it checks the type it projects out. -/
theorem read_some {store : Store} {level : Nat} {ty : Ty} {value : Value ty}
    (read : store.read level ty = some value) : store level = some ⟨ty, value⟩ := by
  unfold Store.read at read
  split at read
  · simp at read
  · next entry found =>
      split at read
      · next equal => subst equal; cases entry; simp_all
      · simp at read

/-- An operation that does not sample and does not branch: everything except
the two draws, the code case, the mapped code region, and the guarded loop.
`runOps` and `evalOps` agree on one of these, because the five clauses that
separate them are keyed on exactly these five mnemonics. -/
def Quiet (op : Op) : Prop :=
  op.mnemonic ≠ .uniform ∧ op.mnemonic ≠ .categorical ∧ op.mnemonic ≠ .codeCase ∧
    op.mnemonic ≠ .vmap ∧ op.mnemonic ≠ .loop ∧ op.mnemonic ≠ .listIterate

/-- What a lowering promises about sampling: a value or an argument telescope
lowers to quiet operations, and a computation promises nothing. -/
def Quieted : (judgment : Judgment) → List Op → Prop
  | .val _, ops => ∀ op ∈ ops, Quiet op
  | .args _, ops => ∀ op ∈ ops, Quiet op
  | .code _ _, _ => True

theorem quiet_mk {mnemonic : Mnemonic} {operands : List Nat} {result : Ty}
    {attributes : List (String × Attr)} {regions : List Region}
    (fine : mnemonic ≠ .uniform ∧ mnemonic ≠ .categorical ∧ mnemonic ≠ .codeCase ∧
      mnemonic ≠ .vmap ∧ mnemonic ≠ .loop ∧ mnemonic ≠ .listIterate) :
    Quiet (.mk mnemonic operands result attributes regions) := fine

/-- A value never samples. Every operation the lowering writes for a value or
an argument telescope is quiet, so the probabilistic evaluator agrees with the
deterministic one there. -/
theorem emit_quiet : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → ∀ (scope : List Nat) (next : Nat),
      Quieted judgment (emit budget phrase scope next).2.1 := by
  intro context judgment phrase
  induction phrase with
  | ret _ _ | realFn _ _ _ | prim _ _ _ | lift _ _ | bind _ _ _ _ | score _ | normalize _
  | superpose _ _ _ | mem _ _ _ | sumCases _ _ _ _ _ _ | vmap _ _ _ _
  | force _ | recur _ => intro _ _; trivial
  | var _ | argsNil | thunk _ _ =>
      intro scope next op member
      simp [emit, outside] at member
  | literal form value =>
      intro scope next op member
      cases form with
      | index shape =>
          simp only [emit, literalOps, List.mem_append, List.mem_map, List.mem_singleton] at member
          rcases member with ⟨_, _, rfl⟩ | rfl
          · exact quiet_mk (by decide)
          · exact quiet_mk (by decide)
      | tensor =>
          simp only [emit, literalOps, List.mem_cons, List.not_mem_nil, or_false] at member
          subst member
          exact quiet_mk (by decide)
  | listNil | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ =>
      intro scope next op member
      simp only [emit, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      exact quiet_mk (by decide)
  | nullary op =>
      intro scope next op' member
      cases op
      simp only [emit, nullaryOps, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact quiet_mk (by decide)
  | lam _ childIH | tabulate _ childIH =>
      intro scope next op member
      simp only [emit, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      exact quiet_mk (by decide)
  | projectFirst _ childIH | projectSecond _ childIH | inl _ childIH | inr _ childIH
  | listView _ childIH | unary _ _ childIH
  | reduce _ _ _ childIH =>
      intro scope next op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with child | rfl
      · exact childIH _ _ _ child
      · exact quiet_mk (by
          first | decide | cases ‹Reduction› <;> decide | cases ‹UnaryOp _ _› <;> decide)
  | listCons _ _ leftIH rightIH | atomEq _ _ leftIH rightIH | pair _ _ leftIH rightIH | app _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH | indexArith _ _ _ leftIH rightIH
  | binary _ _ _ leftIH rightIH | tensorIndex _ _ leftIH rightIH =>
      intro scope next op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (left | right) | rfl
      · exact leftIH _ _ _ left
      · exact rightIH _ _ _ right
      · exact quiet_mk (by
          first | decide | cases ‹BinaryOp _ _ _› <;> decide | cases ‹IndexArith› <;> decide)
  | listFold _ _ _ conditionIH trueIH falseIH | ite _ _ _ conditionIH trueIH falseIH =>
      intro scope next op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with ((condition | yes) | no) | rfl
      · exact conditionIH _ _ _ condition
      · exact trueIH _ _ _ yes
      · exact falseIH _ _ _ no
      · exact quiet_mk (by decide)
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro scope next op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with scrutinee | rfl
      · exact scrutineeIH _ _ _ scrutinee
      · exact quiet_mk (by decide)
  | argsCons _ _ firstIH restIH =>
      intro scope next op member
      simp only [emit, List.mem_append] at member
      rcases member with first | rest
      · exact firstIH _ _ _ first
      · exact restIH _ _ _ rest

/-! ### Reading one level back as a measure

Every code construct ends the same way: the operation writes its answer at its
own level and the next thing reads it back. `readMeasure` is that read as a
measure, so the read-back is one `bind` rather than a fresh case split each
time. -/

/-- One level of a store, read back as a point mass, and no mass where the
level does not hold a value of that type. -/
def readMeasure (level : Nat) (ty : Ty) (store : Store) : Finite.Table (Value ty) :=
  match store.read level ty with
  | some value => Finite.Table.dirac value
  | none => 0

theorem readMeasure_of_read {level : Nat} {ty : Ty} {store : Store} {value : Value ty}
    (read : store.read level ty = some value) :
    readMeasure level ty store = Finite.Table.dirac value := by
  rw [readMeasure, read]

/-- A measure whose every store answers at one level reads back as a bind. -/
theorem bindTable?_readMeasure {level : Nat} {ty : Ty} (measure : Finite.Table Store)
    (defined : ∀ row ∈ measure.weights,
      ∃ value, row.1.read level ty = some value) :
    Finite.bindTable? measure
        (fun final => (final.read level ty).map Finite.Table.dirac)
      = some (Finite.Table.bind measure (readMeasure level ty)) := by
  refine Finite.bindTable?_of_rows measure (readMeasure level ty) _ ?_
  intro row member
  obtain ⟨value, read⟩ := defined row member
  rw [read, Option.map_some, readMeasure_of_read read]


/-- A quiet prefix sequences. The probabilistic run of a block that begins with
operations that cannot sample is the probabilistic run of what follows, from
the store the deterministic run of the prefix reached.

This is the only sequencing law the code cases get, and it is the strongest one
available: a run does not decompose at an arbitrary cut, because a draw is
integrated only where the `church.ret` that closes it appears, which may be in
the operations that follow. A quiet prefix has no open draw to close. -/
theorem runOps_append_quiet : (before : List Op) → (∀ op ∈ before, Quiet op) →
    (rest : List Op) → (store final : Store) → (next : Nat) →
    evalOps store next before = some final →
    runOps store next (before ++ rest) = runOps final (next + Op.levelsOf before) rest
  | [], _, rest, store, final, next, ran => by
      simp only [evalOps, Option.some.injEq] at ran
      subst ran
      simp only [List.nil_append, Op.levelsOf, Nat.add_zero]
  | op :: more, quiet, rest, store, final, next, ran => by
      have head : Quiet op := quiet op (List.mem_cons_self ..)
      have tail : ∀ other ∈ more, Quiet other :=
        fun other member => quiet other (List.mem_cons_of_mem _ member)
      rw [evalOps] at ran
      match found : evalOp store next op with
      | none => rw [found] at ran; simp at ran
      | some entry =>
          rw [found] at ran
          simp only [Option.bind_some] at ran
          rw [List.cons_append,
            runOps.eq_8 store next op (more ++ rest)
              (fun attributes equal => head.1 (by rw [equal]; rfl))
              (fun weights count attributes equal => head.2.1 (by rw [equal]; rfl))
              (fun scrutinee result attributes onLeft onRight equal =>
                head.2.2.1 (by rw [equal]; rfl))
              (fun values shape element attributes region equal =>
                head.2.2.2.1 (by rw [equal]; rfl))
              (fun result attributes body yielded equal =>
                head.2.2.2.2.1 (by rw [equal]; rfl))
              (fun initial values result attributes region equal =>
                head.2.2.2.2.2 (by rw [equal]; rfl)),
            found, Option.bind_some,
            runOps_append_quiet more tail rest _ final _ ran, Op.levelsOf, Nat.add_assoc]

/-! ### The answer a code operation writes at its own level

`church.case` and `church.vmap` both finish the same way: the measure their
region produced is turned into a measure over stores by writing each answer at
the operation's own level, and whatever follows reads it back from there. The
three lemmas here are that round trip -- what the stores extend, that the level
is readable, and that reading it back recovers the measure the region gave. -/

/-- Writing each answer at one level, as a table over stores. -/
def answerStores {ty : Ty} (store : Store) (level : Nat)
    (answers : Finite.Table (Value ty)) : Finite.Table Store :=
  Finite.Table.bind answers fun answer => Finite.Table.dirac (store.set level ⟨ty, answer⟩)

/-- Every row of that table is one answer written at the level, so what holds
of all the answers holds of all its rows. -/
theorem mem_answerStores_of {ty : Ty} (final : Store) (level : Nat) (property : Store → Prop)
    (answers : Finite.Table (Value ty))
    (each : ∀ answer ∈ answers.weights, property (final.set level ⟨ty, answer.1⟩)) :
    ∀ row ∈ (answerStores final level answers).weights, property row.1 := by
  obtain ⟨weights⟩ := answers
  refine mem_bind _ property weights ?_
  intro row member inner inside
  rw [show (Finite.Table.dirac (final.set level (⟨ty, row.1⟩ : Entry))).weights
      = [(final.set level ⟨ty, row.1⟩, Finite.NNTerm.one)] from rfl, List.mem_singleton] at inside
  rw [inside]
  exact each row member

theorem extends_answerStores {ty : Ty} {store final : Store} {next level : Nat}
    (answers : Finite.Table (Value ty)) (grown : Extends store final next)
    (below : next ≤ level) :
    ∀ row ∈ (answerStores final level answers).weights, Extends store row.1 next :=
  mem_answerStores_of final level (fun stored => Extends store stored next) answers fun _ _ =>
    extends_trans below grown (extends_set final level _)

/-- Binding a kernel against the stores a code operation writes is binding it
against the answers themselves. The write is a point mass, so it moves no mass
and the rows stay in the order the region produced them. -/
theorem bind_answerStores {ty : Ty} {β : Type} (final : Store) (level : Nat)
    (answers : Finite.Table (Value ty)) (kernel : Store → Finite.Table β) :
    Finite.Table.Same (Finite.Table.bind (answerStores final level answers) kernel)
      (Finite.Table.bind answers fun answer => kernel (final.set level ⟨ty, answer⟩)) :=
  (Finite.Table.Same.bind_assoc _ _ _).trans
    (Finite.Table.Same.bind (Finite.Table.Same.refl answers) fun _ _ =>
      Finite.Table.Same.dirac_bind _ _)

/-- Every value a code operation's stores carry, at their rows, is an answer
written at the level. -/
theorem mem_answerStores {ty : Ty} (final : Store) (level : Nat)
    (answers : Finite.Table (Value ty)) :
    ∀ row ∈ (answerStores final level answers).weights,
      ∃ answer ∈ answers.weights, row.1 = final.set level ⟨ty, answer.1⟩ :=
  mem_answerStores_of final level
    (fun stored => ∃ answer ∈ answers.weights, stored = final.set level ⟨ty, answer.1⟩) answers
    fun answer member => ⟨answer, member, rfl⟩

/-- The values a code's stores carry, read back at its level. -/
def answersOf (ty : Ty) (level : Nat) (measure : Finite.Table Store) :
    Finite.Table (Value ty) :=
  Finite.Table.bind measure (readMeasure level ty)

theorem bindTable?_answersOf {ty : Ty} {level : Nat} {measure : Finite.Table Store}
    (readable : ∀ row ∈ measure.weights, ∃ carried, row.1.read level ty = some carried) :
    Finite.bindTable? measure
        (fun final => (final.read level ty).map Finite.Table.dirac)
      = some (answersOf ty level measure) :=
  bindTable?_readMeasure _ readable

theorem integral_answersOf {ty : Ty} {level : Nat} (measure : Finite.Table Store)
    (integrand : Value ty → Finite.NNTerm) :
    ((answersOf ty level measure).integral integrand).denote
      = (measure.integral fun mid => (readMeasure level ty mid).integral integrand).denote :=
  Finite.Table.integral_bind _ _ integrand

/-- Two store tables that are `Same` read back the same answers. -/
theorem answersOf_same {ty : Ty} {level : Nat} {left right : Finite.Table Store}
    (same : Finite.Table.Same left right) :
    Finite.Table.Same (answersOf ty level left) (answersOf ty level right) :=
  Finite.Table.Same.bind same fun _ _ => Finite.Table.Same.refl _

theorem reaches_answers {ty : Ty} {level : Nat} {measure : Finite.Table Store}
    {mu : Finite.Table (ty.denote Finite.base)} (reaches : Reaches ty level measure mu) :
    ∀ row ∈ (answersOf ty level measure).weights,
      ∃ semantic, Related ty row.1 semantic ∧ Supported mu semantic := by
  refine mem_bind _ (fun answer => ∃ semantic, Related ty answer semantic ∧
    Supported mu semantic) measure.weights ?_
  intro row member inner inside
  obtain ⟨carried, semantic, read, pair, supported⟩ := reaches row member
  rw [readMeasure_of_read read] at inside
  simp only [Finite.Table.dirac, List.mem_cons, List.not_mem_nil, or_false] at inside
  subst inside
  exact ⟨semantic, pair, supported⟩

/-- And the answers integrate as the stores did. `Reaches` and `RelatedStores`
together say exactly that a run's answers are `Linked` to the graph's measure,
which is what a region owes the `vmap` product. -/
theorem agreeing_answersOf {ty : Ty} {level : Nat} {frame : Store → Prop}
    {measure : Finite.Table Store} {mu : Finite.Table (ty.denote Finite.base)}
    (related : RelatedStores ty level frame measure mu) :
    Agreeing (Related ty) (answersOf ty level measure) mu := by
  intro atStored atSemantic agreement
  rw [integral_answersOf]
  refine related _ atSemantic fun mid _ carried semantic supported read pair => ?_
  rw [readMeasure_of_read read, Finite.Table.integral_dirac]
  exact agreement carried semantic supported pair

theorem linked_answersOf {ty : Ty} {level : Nat} {frame : Store → Prop}
    {measure : Finite.Table Store} {mu : Finite.Table (ty.denote Finite.base)}
    (reaches : Reaches ty level measure mu)
    (related : RelatedStores ty level frame measure mu) :
    Linked (Related ty) (answersOf ty level measure) mu :=
  ⟨agreeing_answersOf related, reaches_answers reaches⟩

/-- A code operation that writes one answer at its own level reaches what its
region reached. -/
theorem reaches_answerStores {ty : Ty} {level : Nat} (final : Store)
    {answers : Finite.Table (Value ty)} {mu : Finite.Table (ty.denote Finite.base)}
    (reaching : Reaching (Related ty) answers mu) :
    Reaches ty level (answerStores final level answers) mu := by
  refine mem_bind _ (fun reached : Store => ∃ (carried : Value ty)
    (semantic : ty.denote Finite.base),
      reached.read level ty = some carried ∧ Related ty carried semantic ∧
        Supported mu semantic) answers.weights ?_
  intro answer member inner inside
  simp only [Finite.Table.dirac, List.mem_cons, List.not_mem_nil, or_false] at inside
  subst inside
  obtain ⟨semantic, pair, supported⟩ := reaching answer member
  exact ⟨answer.1, semantic, Store.read_set_self _ _ _ _, pair, supported⟩

/-- And it integrates as its region did, because the write is a point mass and
the read is exact. -/
theorem relatedStores_answerStores {ty : Ty} {level : Nat} (final : Store)
    {outerFrame : Store → Prop} {answers : Finite.Table (Value ty)}
    {mu : Finite.Table (ty.denote Finite.base)}
    (agreeing : Agreeing (Related ty) answers mu)
    (framed : ∀ carried : Value ty, outerFrame (final.set level ⟨ty, carried⟩)) :
    RelatedStores ty level outerFrame (answerStores final level answers) mu := by
  intro atStored atSemantic agreement
  rw [show ((answerStores final level answers).integral atStored).denote
      = (answers.integral (fun answer => atStored (final.set level ⟨ty, answer⟩))).denote from by
      rw [answerStores, Finite.Table.integral_bind]
      exact Finite.Table.integral_congr _ fun _ _ => Finite.Table.integral_dirac _ _]
  refine agreeing _ atSemantic fun carried semantic supported pair => ?_
  exact agreement _ (framed carried) carried semantic supported
    (Store.read_set_self _ _ _ _) pair

/-- A code operation that follows a quiet prefix and writes one answer at its
own level realizes whatever its answers are linked to. `church.case`,
`church.vmap` and `church.loop` all end this way, and differ only in how their
regions produce the answers. -/
theorem realizes_answers {ty : Ty} {store final : Store} {next level : Nat}
    {before : List Op} {op : Op} {answers : Finite.Table (Value ty)}
    {mu : Finite.Table (ty.denote Finite.base)}
    (quiet : ∀ op ∈ before, Quiet op) (ran : evalOps store next before = some final)
    (grown : Extends store final next) (count : level = next + Op.levelsOf before)
    (step : ∀ rest, runOps final level (op :: rest) =
      Finite.bindTable? answers fun answer =>
        runOps (final.set level ⟨ty, answer⟩) (level + op.levels) rest)
    (linked : Linked (Related ty) answers mu) :
    ∃ measure : Finite.Table Store,
      (∀ (rest : List Op) (kernel : Store → Finite.Table Store),
        (∀ row ∈ measure.weights,
          runOps row.1 (next + Op.levelsOf (before ++ [op])) rest = some (kernel row.1)) →
        ∃ ran, runOps store next (before ++ [op] ++ rest) = some ran ∧
          Finite.Table.Same ran (Finite.Table.bind measure kernel)) ∧
      (∀ row ∈ measure.weights, Extends store row.1 next) ∧
      Reaches ty level measure mu ∧
      RelatedStores ty level (fun mid => Extends store mid next) measure mu := by
  have below : next ≤ level := by omega
  refine ⟨answerStores final level answers, ?_, extends_answerStores _ grown below,
    reaches_answerStores final linked.2,
    relatedStores_answerStores final linked.1 fun _ =>
      extends_trans below grown (extends_set final level _)⟩
  intro rest kernel each
  refine ⟨_, ?_, (bind_answerStores final level answers kernel).symm⟩
  rw [List.append_assoc, runOps_append_quiet _ quiet _ _ _ _ ran, ← count,
    List.singleton_append, step]
  refine Finite.bindTable?_of_rows _ _ _ fun answer member => ?_
  obtain ⟨weight, carried⟩ := mem_bind_of_mem
    (fun value => Finite.Table.dirac (final.set level (⟨ty, value⟩ : Entry))) answers.weights
    answer member (final.set level ⟨ty, answer.1⟩, Finite.NNTerm.one) (List.mem_singleton_self _)
  have row := each _ carried
  simp only [Op.levelsOf_append, Op.levelsOf, Nat.add_zero, ← Nat.add_assoc, ← count] at row
  exact row

/-! ### What a code's relation gives back

That a code's stores read back at its level, and the two facts about
`bindTable?` a bind needs: that a table it built is a bind of the tables it
ran, and that every value those tables carry is a value it carries. -/

/-- A code's stores are readable at its level, because each of them answers to
a value the graph carries. -/
theorem readable_of_reaches {ty : Ty} {level : Nat} {measure : Finite.Table Store}
    {mu : Finite.Table (ty.denote Finite.base)} (reaches : Reaches ty level measure mu) :
    ∀ row ∈ measure.weights, ∃ carried, row.1.read level ty = some carried :=
  fun row member =>
    match reaches row member with
    | ⟨carried, _, read, _, _⟩ => ⟨carried, read⟩

/-- Tables that are `Same` carry the same stores, so they are readable alike. -/
@[trust_claim] theorem readable_of_same {ty : Ty} {level : Nat} {left right : Finite.Table Store}
    (same : Finite.Table.Same left right)
    (readable : ∀ row ∈ right.weights, ∃ carried, row.1.read level ty = some carried) :
    ∀ row ∈ left.weights, ∃ carried, row.1.read level ty = some carried := by
  intro row member
  obtain ⟨twin, inside, name⟩ := same.mem member
  rw [← name]
  exact readable twin inside

/-- A table a `bindTable?` built is the bind of the tables it ran. -/
theorem bindTable?_eq_bind {α β : Type} (continuation : α → Option (Finite.Table β)) :
    (weights : List (α × Finite.NNTerm)) → (result : Finite.Table β) →
    Finite.bindTable? (⟨weights⟩ : Finite.Table α) continuation = some result →
    result = Finite.Table.bind (⟨weights⟩ : Finite.Table α)
      fun value => (continuation value).getD ⟨[]⟩
  | [], _, found => by
      rw [Finite.bindTable?_nil] at found
      obtain rfl := Option.some.inj found
      rfl
  | head :: rest, _, found => by
      rw [Finite.bindTable?_cons] at found
      cases inner : continuation head.1 with
      | none => rw [inner] at found; simp at found
      | some innerMu =>
          rw [inner, Option.bind_some] at found
          cases recursed : Finite.bindTable? (⟨rest⟩ : Finite.Table α) continuation with
          | none => rw [recursed] at found; simp at found
          | some tailMu =>
              rw [recursed, Option.map_some] at found
              obtain rfl := Option.some.inj found
              rw [show Finite.Table.bind (⟨head :: rest⟩ : Finite.Table α)
                    (fun value => (continuation value).getD (⟨[]⟩ : Finite.Table β))
                  = ⟨(Finite.Table.scale head.2
                        ((continuation head.1).getD (⟨[]⟩ : Finite.Table β))).weights
                      ++ (Finite.Table.bind (⟨rest⟩ : Finite.Table α)
                          fun value =>
                            (continuation value).getD
                              (⟨[]⟩ : Finite.Table β)).weights⟩ from rfl,
                ← bindTable?_eq_bind continuation rest tailMu recursed, inner]
              rfl

/-! ### Sequencing a bind

A bind emits no operation of its own: its source's block and its body's block
run one after the other, and the body reads the bound variable at the level the
source's last operation wrote. So the body must be run once per row of the
source's stores, from that row's store, in an environment that binds that row's
value -- which is what a matching supplies and an integral does not.

The body's measure has to be a total function of the store it starts from,
because the sequencing clause binds a kernel. `runOpsOr` is that function: the
block's measure where the block runs, and no mass where it does not. Every row
that carries mass does run, so the difference never shows.
-/

/-- A block's measure, and no mass where the block does not run. -/
def runOpsOr (store : Store) (next : Nat) (ops : List Op) : Finite.Table Store :=
  (runOps store next ops).getD ⟨[]⟩

theorem runOpsOr_of_runOps {store : Store} {next : Nat} {ops : List Op}
    {measure : Finite.Table Store} (ran : runOps store next ops = some measure) :
    runOpsOr store next ops = measure := by
  rw [runOpsOr, ran]
  rfl

/-- A binder that names a level already written, rather than a fresh one. A
`bind` binds its variable to the source's own result level. -/
theorem agrees_at {context : Ctx} {ty : Ty} {scope : List Nat}
    {environment : Env Finite.base context} {store : Store} {level : Nat}
    {stored : Value ty} {semantic : ty.denote Finite.base}
    (agrees : Agrees scope environment store)
    (read : store.read level ty = some stored)
    (related : Related ty stored semantic) :
    Agrees (context := ty :: context) (level :: scope) (semantic, environment) store := by
  intro other bound
  match bound with
  | .head => exact ⟨stored, read, related⟩
  | .tail inner =>
      obtain ⟨carried, reads, outerRelated⟩ := agrees inner
      refine ⟨carried, ?_, outerRelated⟩
      rw [show varIndex (Var.tail inner) = varIndex inner + 1 from rfl, List.getD_cons_succ]
      exact reads

/-- A region's block argument, written at a level past the frame, places the
region's body one level above it. -/
theorem Placed.cons {context : Ctx} {ty : Ty} {scope : List Nat} {next level : Nat}
    {store final : Store} {environment : Env Finite.base context}
    {carried : Value ty} {value : ty.denote Finite.base}
    (placed : Placed scope next store environment) (grown : Extends store final next)
    (above : next ≤ level) (related : Related ty carried value) :
    Placed (context := ty :: context) (level :: scope) (level + 1)
      (final.set level ⟨ty, carried⟩) (value, environment) where
  long := by simpa using Nat.succ_le_succ placed.long
  fresh other member := by
    rcases List.mem_cons.mp member with rfl | tail
    · omega
    · have := placed.fresh other tail
      omega
  agrees := agrees_cons placed.long
    (fun other member => Nat.lt_of_lt_of_le (placed.fresh other member) above)
    (agrees_of_extends (scope_bounded placed.long placed.fresh) placed.agrees grown) related

/-- A `bind`'s body is placed at the level its source wrote, from wherever the
source's run stopped. -/
theorem Placed.bind {context : Ctx} {ty : Ty} {scope : List Nat} {next later level : Nat}
    {store mid : Store} {environment : Env Finite.base context}
    {carried : Value ty} {value : ty.denote Finite.base}
    (placed : Placed scope next store environment) (grown : Extends store mid next)
    (growth : next ≤ later) (below : level < later) (read : mid.read level ty = some carried)
    (related : Related ty carried value) :
    Placed (context := ty :: context) (level :: scope) later mid (value, environment) where
  long := by simpa using Nat.succ_le_succ placed.long
  fresh other member := by
    rcases List.mem_cons.mp member with rfl | tail
    · exact below
    · exact Nat.lt_of_lt_of_le (placed.fresh other tail) growth
  agrees := agrees_at
    (agrees_of_extends (scope_bounded placed.long placed.fresh) placed.agrees grown) read related

/-- A `bindTable?` that succeeded ran its continuation at every row. -/
theorem bindTable?_mem {α β : Type} (continuation : α → Option (Finite.Table β)) :
    (weights : List (α × Finite.NNTerm)) → (result : Finite.Table β) →
    Finite.bindTable? (⟨weights⟩ : Finite.Table α) continuation = some result →
    ∀ row ∈ weights, ∃ inner, continuation row.1 = some inner
  | [], _, _, _, member => by simp at member
  | head :: rest, result, found, row, member => by
      rw [Finite.bindTable?_cons] at found
      cases inner : continuation head.1 with
      | none => rw [inner] at found; simp at found
      | some innerMu =>
          rcases List.mem_cons.mp member with rfl | tail
          · exact ⟨innerMu, inner⟩
          · rw [inner, Option.bind_some] at found
            cases recursed :
                Finite.bindTable? (⟨rest⟩ : Finite.Table α) continuation with
            | none => rw [recursed] at found; simp at found
            | some tailMu =>
                exact bindTable?_mem continuation rest tailMu recursed row tail

end RePPL.Choir
