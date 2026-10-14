import RePPL.Choir.Sound.Value
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Soundness of a uniform draw and the code bound to it.

What a lowered value never does under a live draw, the threshold flip, and the
decoder a bind on a draw lowers to.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open Problib.Probability
open Problib.Real Problib.Measure.Real Problib.Real.Construction

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-! ### What a lowered value never does under a draw

A threshold tree's leaf is lowered at the outer scope, and every level it names
is either an outer variable's, which is below the draw, or one it defined
itself, which is above. So none of its operations compares the draw, and a
symbolic run passes through them as the deterministic one would. Nor do they
close the draw's grade boundary: a value lowers to no `church.ret` of its own,
so the boundary is where the lowering of the enclosing `ret` put it. -/

/-- `emit` never moves its counter backwards. -/
theorem emit_grows {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    ∀ (scope : List Nat) (next : Nat), next ≤ (emit budget phrase scope next).2.2 := by
  induction phrase using Phrase.loop_induction with
  | var _ | argsNil | lift _ _ | score _ | normalize _ | superpose _ _ _ | mem _ _ _
  | thunk _ _ =>
      intro scope next
      simp [emit, outside]
  | force value _ iterated =>
      intro scope next
      cases_iterate value as step rest done values start then
        obtain ⟨startIH, valuesIH, stepIH⟩ := iterated
        exact Nat.le_trans (valuesIH scope next)
          (Nat.le_trans (startIH scope _) (Nat.le_trans (Nat.le_add_right _ 4)
            (stepIH (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) ::
              0 :: ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) :: scope)
              ((emit budget start scope (emit budget values scope next).2.2).2.2 + 4))))
      else exact Nat.le_refl _
  | literal form value =>
      intro scope next
      cases form with
      | index shape => simp only [emit, literalOps]; omega
      | tensor => simp only [emit, literalOps]; omega
  | recur body _ sourceIH =>
      intro scope next
      cases body with
      | bind source continuation =>
          exact Nat.le_trans (Nat.le_succ next) (sourceIH (0 :: scope) (next + 1))
      | _ => simp [emit, outside]
  | listNil | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ =>
      intro scope next
      simp only [emit]
      omega
  | nullary op =>
      intro scope next
      cases op
      simp only [emit, nullaryOps]
      omega
  | projectFirst child childIH | projectSecond child childIH | inl child childIH
  | listView child childIH | inr child childIH | unary _ child childIH
  | reduce _ _ child childIH
  | ret child childIH | realFn _ child childIH =>
      intro scope next
      exact Nat.le_succ_of_le (childIH scope next)
  | prim primitive child childIH =>
      intro scope next
      cases primitive <;> exact Nat.le_succ_of_le (childIH scope next)
  | listCons left right leftIH rightIH
  | atomEq left right leftIH rightIH | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | pair left right leftIH rightIH
  | app left right leftIH rightIH | binary _ left right leftIH rightIH
  | tensorIndex left right leftIH rightIH =>
      intro scope next
      exact Nat.le_succ_of_le
        (Nat.le_trans (leftIH scope next) (rightIH scope (emit budget left scope next).2.2))
  | argsCons first rest firstIH restIH =>
      intro scope next
      exact Nat.le_trans (firstIH scope next) (restIH scope (emit budget first scope next).2.2)
  | listFold condition onTrue onFalse conditionIH trueIH falseIH
  | ite condition onTrue onFalse conditionIH trueIH falseIH =>
      intro scope next
      exact Nat.le_succ_of_le (Nat.le_trans (conditionIH scope next)
        (Nat.le_trans (trueIH scope (emit budget condition scope next).2.2)
          (falseIH scope (emit budget onTrue scope (emit budget condition scope next).2.2).2.2)))
  | lam body bodyIH | tabulate body bodyIH =>
      intro scope next
      exact Nat.le_trans (Nat.le_add_right next 2) (bodyIH ((next + 1) :: scope) (next + 2))
  | bind source body sourceIH bodyIH returnedIH =>
      intro scope next
      have ordinary (miss : RePPL.Distributions.Categorical.call? (.bind source body) = none) :
          next ≤ (emit budget (.bind source body) scope next).2.2 := by
        rw [emit_bind_of_miss _ _ _ miss]
        exact Nat.le_trans (sourceIH scope next)
          (bodyIH ((emit budget source scope next).1 :: scope) (emit budget source scope next).2.2)
      cases source with
      | ret weights =>
          cases found : RePPL.Distributions.Categorical.tail? body with
          | none => exact ordinary (by simp [RePPL.Distributions.Categorical.call?, found])
          | some tail =>
              rw [emit_bind_of_tail _ _ _ tail found]
              exact Nat.le_succ_of_le (returnedIH scope next)
      | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))
  | vmap values body valuesIH bodyIH =>
      intro scope next
      exact Nat.le_trans (valuesIH scope next)
        (Nat.le_trans (Nat.le_add_right _ 2)
          (bodyIH (((emit budget values scope next).2.2 + 1) :: scope)
            ((emit budget values scope next).2.2 + 2)))
  | valueSumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH
  | sumCases scrutinee onLeft onRight scrutineeIH leftIH rightIH =>
      intro scope next
      have first := scrutineeIH scope next
      have second := leftIH (((emit budget scrutinee scope next).2.2 + 1) :: scope)
        ((emit budget scrutinee scope next).2.2 + 2)
      have third := rightIH
        ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
        ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)
      exact Nat.le_trans first (Nat.le_trans (Nat.le_add_right _ 2)
        (Nat.le_trans second (Nat.le_trans (Nat.le_add_right _ 1) third)))

theorem ne_of_below {level draw next : Nat} (below : draw < next) (grows : next ≤ level) :
    level ≠ draw := by
  omega

/-- An operation a draw's symbolic run passes through untouched: it compares no
level against the draw, and it does not close the draw's grade boundary. -/
def Inert (draw : Nat) (op : Op) : Prop :=
  Blind draw op ∧ op.mnemonic ≠ .ret

theorem inert_mk {draw : Nat} {mnemonic : Mnemonic} {operands : List Nat} {result : Ty}
    {attributes : List (String × Attr)} {regions : List Region}
    (fine : mnemonic ≠ .intervalLt ∧ mnemonic ≠ .ret) :
    Inert draw (.mk mnemonic operands result attributes regions) :=
  ⟨fun _ _ _ equal => absurd (congrArg Op.mnemonic equal) fine.1, fine.2⟩

theorem inert_intervalLt {draw left right : Nat} {attributes : List (String × Attr)}
    (distinct : left ≠ draw) :
    Inert draw (.mk .intervalLt [left, right] (ty% 𝔹) attributes []) :=
  ⟨fun _ _ _ equal => by cases equal; exact distinct,
    show Mnemonic.intervalLt ≠ Mnemonic.ret by decide⟩

/-- What a value's lowering promises a draw it does not mention: its level is
not the draw's, and none of its operations reads the draw or closes it. -/
def Unread (draw : Nat) : (judgment : Judgment) → Lowered judgment → List Op → Prop
  | .val _, level, ops => level ≠ draw ∧ ∀ op ∈ ops, Inert draw op
  | .args _, _, _ => True
  | .code _ _, _, _ => True

/-- A value lowered at a scope that does not hold the draw, from a counter above
it, does not read the draw. -/
theorem emit_unread {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    ∀ (scope : List Nat) (next draw : Nat), context.length ≤ scope.length →
      draw ∉ scope → draw < next →
      Unread draw judgment (emit budget phrase scope next).1 (emit budget phrase scope next).2.1 := by
  induction phrase with
  | ret _ _ | realFn _ _ _ | prim _ _ _ | lift _ _ | bind _ _ _ _ | score _ | normalize _
  | superpose _ _ _ | mem _ _ _ | sumCases _ _ _ _ _ _ | vmap _ _ _ _
  | force _ _ | recur _ _ | argsNil | argsCons _ _ _ _ =>
      intro _ _ _ _ _ _
      trivial
  | literal form value =>
      intro scope next draw _ _ below
      cases form with
      | index shape =>
          refine ⟨?_, ?_⟩
          · simp only [emit, literalOps]
            exact ne_of_below below (Nat.le_add_right next shape.length)
          · intro op member
            simp only [emit, literalOps, List.mem_append, List.mem_map,
              List.mem_singleton] at member
            rcases member with ⟨_, _, rfl⟩ | rfl
            · exact inert_mk (by decide)
            · exact inert_mk (by decide)
      | tensor =>
          refine ⟨ne_of_below below (Nat.le_refl _), ?_⟩
          intro op member
          simp only [emit, literalOps, List.mem_cons, List.not_mem_nil, or_false] at member
          subst member
          exact inert_mk (by decide)
  | var bound =>
      intro scope next draw long absent below
      refine ⟨?_, by simp [emit]⟩
      simp only [emit]
      intro same
      apply absent
      rw [← same]
      have inRange : varIndex bound < scope.length :=
        Nat.lt_of_lt_of_le (varIndex_lt bound) long
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange]
      exact List.getElem_mem inRange
  | thunk _ _ =>
      intro scope next draw long absent below
      exact ⟨ne_of_below below (Nat.le_refl _), fun op member => by simp [emit, outside] at member⟩
  | listNil | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | lam _ _ | tabulate _ _ =>
      intro scope next draw long absent below
      refine ⟨ne_of_below below (Nat.le_refl _), ?_⟩
      intro op member
      simp only [emit, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      exact inert_mk (by decide)
  | nullary op =>
      intro scope next draw long absent below
      cases op
      refine ⟨ne_of_below below (Nat.le_succ _), ?_⟩
      intro op member
      simp only [emit, nullaryOps, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact inert_mk (by decide)
  | projectFirst child childIH | projectSecond child childIH | inl child childIH
  | listView child childIH | inr child childIH | unary _ child childIH
  | reduce _ _ child childIH =>
      intro scope next draw long absent below
      have grows := emit_grows (budget := budget) child scope next
      obtain ⟨_, childInert⟩ := childIH scope next draw long absent below
      refine ⟨ne_of_below below grows, ?_⟩
      intro op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with inner | rfl
      · exact childInert op inner
      · exact inert_mk (by
          first | decide | cases ‹Reduction› <;> decide | cases ‹UnaryOp _ _› <;> decide)
  | listCons left right leftIH rightIH
  | atomEq left right leftIH rightIH | indexEq left right leftIH rightIH
  | indexArith _ left right leftIH rightIH
  | pair left right leftIH rightIH
  | app left right leftIH rightIH | tensorIndex left right leftIH rightIH =>
      intro scope next draw long absent below
      have first := emit_grows (budget := budget) left scope next
      have second := emit_grows (budget := budget) right scope (emit budget left scope next).2.2
      obtain ⟨_, leftInert⟩ := leftIH scope next draw long absent below
      obtain ⟨_, rightInert⟩ :=
        rightIH scope (emit budget left scope next).2.2 draw long absent (by omega)
      refine ⟨ne_of_below below (Nat.le_trans first second), ?_⟩
      intro op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (inner | inner) | rfl
      · exact leftInert op inner
      · exact rightInert op inner
      · exact inert_mk (by first | decide | cases ‹IndexArith› <;> decide)
  | binary operation left right leftIH rightIH =>
      intro scope next draw long absent below
      have first := emit_grows (budget := budget) left scope next
      have second := emit_grows (budget := budget) right scope (emit budget left scope next).2.2
      obtain ⟨leftLevel, leftInert⟩ := leftIH scope next draw long absent below
      obtain ⟨_, rightInert⟩ :=
        rightIH scope (emit budget left scope next).2.2 draw long absent (by omega)
      refine ⟨ne_of_below below (Nat.le_trans first second), ?_⟩
      intro op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (inner | inner) | rfl
      · exact leftInert op inner
      · exact rightInert op inner
      · cases operation
        case intervalLt => exact inert_intervalLt leftLevel
        all_goals exact inert_mk (by decide)
  | listFold condition onTrue onFalse conditionIH trueIH falseIH
  | ite condition onTrue onFalse conditionIH trueIH falseIH =>
      intro scope next draw long absent below
      have first := emit_grows (budget := budget) condition scope next
      have second := emit_grows (budget := budget) onTrue scope (emit budget condition scope next).2.2
      have third := emit_grows (budget := budget) onFalse scope
        (emit budget onTrue scope (emit budget condition scope next).2.2).2.2
      obtain ⟨_, conditionInert⟩ := conditionIH scope next draw long absent below
      obtain ⟨_, trueInert⟩ :=
        trueIH scope (emit budget condition scope next).2.2 draw long absent (by omega)
      obtain ⟨_, falseInert⟩ :=
        falseIH scope (emit budget onTrue scope (emit budget condition scope next).2.2).2.2 draw long
          absent (by omega)
      refine ⟨ne_of_below below (Nat.le_trans first (Nat.le_trans second third)), ?_⟩
      intro op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with ((inner | inner) | inner) | rfl
      · exact conditionInert op inner
      · exact trueInert op inner
      · exact falseInert op inner
      · exact inert_mk (by decide)
  | valueSumCases scrutinee _ _ scrutineeIH _ _ =>
      intro scope next draw long absent below
      have grows := emit_grows (budget := budget) scrutinee scope next
      obtain ⟨_, scrutineeInert⟩ := scrutineeIH scope next draw long absent below
      refine ⟨ne_of_below below grows, ?_⟩
      intro op member
      simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with inner | rfl
      · exact scrutineeInert op inner
      · exact inert_mk (by decide)

/-- The first `church.ret` of a block is where the operations before it say. -/
theorem splitRet_append (terminator : Op) (after : List Op) (closes : terminator.mnemonic = .ret) :
    (before : List Op) → (∀ op ∈ before, op.mnemonic ≠ .ret) →
    splitRet (before ++ terminator :: after) = some (before, terminator, after)
  | [], _ => by
      rw [List.nil_append, splitRet]
      split
      · rfl
      · rename_i different
        exact absurd closes different
  | op :: rest, open_ => by
      have head := open_ op (List.mem_cons_self ..)
      rw [List.cons_append, splitRet]
      split
      · rename_i equal
        exact absurd equal head
      · rw [splitRet_append terminator after closes rest
          (fun other member => open_ other (List.mem_cons_of_mem _ member))]

/-- The draw clause of `runOps`, at a block whose grade boundary is known. -/
theorem runOps_uniform (store : Store) (next : Nat) (attributes : List (String × Attr))
    (rest before after : List Op) (terminator : Op)
    (separated : splitRet rest = some (before, terminator, after)) :
    runOps store next (.mk .uniform [] (ty% 𝕀) attributes [] :: rest) =
      ((symOps next (next + 1) before (.leaf store)).bind fun tree =>
          tree.mapM fun final =>
            (evalOp final (next + 1 + Op.levelsOf before) terminator).map fun entry =>
              final.set (next + 1 + Op.levelsOf before) entry).bind fun tree =>
        (integrate (.rat 0) (.rat 1) tree).bind fun table =>
          Finite.bindTable? table fun final =>
            runOps final (next + 1 + Op.levelsOf before + 1) after := by
  rw [runOps]
  split
  · rename_i missing
    rw [separated] at missing
    cases missing
  · rename_i found
    rw [separated] at found
    cases found
    rfl

/-! ### The flip

`Code.flip` is `bind Uniform (ret (intervalLt (var head) (interval literal)))`,
the one shape of `uniformBindTable?` that answers with a threshold table rather
than through a decoder. The dialect writes it as four operations: the draw, the
literal it compares against, the comparison, and the `ret` that closes the grade
boundary. The table the run produces is the integral of a two-leaf tree, and
the graph's is two rows; they are not the same list, and the relation between
them is the integral identity below. -/

/-- The comparison of the live draw against a stored threshold splits. -/
theorem symOp_of_draw (draw right next : Nat) (store : Store)
    (attributes : List (String × Attr)) :
    symOp draw store next (.mk .intervalLt [draw, right] (ty% 𝔹) attributes [])
      = (store.read right (ty% 𝕀)).map fun threshold =>
          Step.branch threshold.val
            (.leaf (store.set next ⟨(ty% 𝔹), true⟩)) (.leaf (store.set next ⟨(ty% 𝔹), false⟩)) := by
  rw [symOp, ite_eq_left rfl]

/-- An interval literal's operation stores the literal's term. -/
theorem evalOp_interval (store : Store) (next : Nat) (literal : IntervalLiteral) :
    evalOp store next (.mk .interval [] .unitInterval (rational literal.value.val) []) =
      some ⟨.unitInterval, Finite.base.intervalLiteral literal⟩ := by
  simp only [evalOp, rational?_rational, Option.bind_some,
    dite_eq_left literal.value.nonnegative, dite_eq_left literal.at_most_one]
  rfl

/-- A band between two literals has the real distance between them as width. -/
theorem width_rat {lower upper : Rat} (order : lower ≤ upper) :
    NNReal.toReal (width (Finite.Term.rat lower).denote (Finite.Term.rat upper).denote) =
      Dedekind.selection.ofRat (upper - lower) := by
  rw [Finite.Term.denote_rat, Finite.Term.denote_rat,
    width_of_le ((Dedekind.ofRat_le_iff lower upper).mpr order), Dedekind.ofRat_sub]

/-- The flip fragment: a draw, a literal threshold, the comparison, and the
`ret` that closes the grade boundary, against the graph's threshold table. -/
theorem sound_threshold (literal : IntervalLiteral) (next : Nat) (store : Store) :
    ∃ measure : Finite.Table Store,
      (∀ (rest : List Op) (kernel : Store → Finite.Table Store),
        (∀ row ∈ measure.weights, runOps row.1 (next + 4) rest = some (kernel row.1)) →
        ∃ ran, runOps store next
            (Op.mk .uniform [] (ty% 𝕀) [] []
              :: Op.mk .interval [] (ty% 𝕀) (rational literal.value.val) []
              :: Op.mk .intervalLt [next, next + 1] (ty% 𝔹) [] []
              :: Op.mk .ret [next + 2] (ty% 𝔹) [] [] :: rest) = some ran ∧
          Finite.Table.Same ran (Finite.Table.bind measure kernel)) ∧
      (∀ row ∈ measure.weights, Extends store row.1 next) ∧
      Reaches (ty% 𝔹) (next + 3) measure (Finite.Table.ofFinite (Finite.thresholdMeasure literal)) ∧
      RelatedStores (ty% 𝔹) (next + 3) (fun mid => Extends store mid next) measure
        (Finite.Table.ofFinite (Finite.thresholdMeasure literal)) := by
  have tree : symOps next (next + 1)
      [Op.mk .interval [] .unitInterval (rational literal.value.val) [],
        Op.mk .intervalLt [next, next + 1] .bool [] []] (Step.leaf store)
      = some (.branch (.rat literal.value.val)
          (.leaf ((store.set (next + 1) ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set
            (next + 2) ⟨.bool, true⟩))
          (.leaf ((store.set (next + 1) ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set
            (next + 2) ⟨.bool, false⟩))) := by
    rw [symOps_cons, bindM_leaf,
      symOp_of_blind next _ store (next + 1) (fun l r a eq => absurd eq (by simp)),
      evalOp_interval, Option.map_some, Option.bind_some]
    show symOps next (next + 2) [Op.mk .intervalLt [next, next + 1] .bool [] []]
        (Step.leaf (store.set (next + 1) ⟨.unitInterval, Finite.base.intervalLiteral literal⟩)) = _
    rw [symOps_cons, bindM_leaf, symOp_of_draw, Store.read_set_self, Option.map_some,
      Option.bind_some, symOps_nil]
    rfl
  -- The two stores the run ends at, one per side of the threshold.
  let ended : Bool → Store := fun value =>
    ((store.set (next + 1) ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set (next + 2)
      ⟨.bool, value⟩).set (next + 3) ⟨.bool, value⟩
  have wrote : ∀ value : Bool,
      Step.mapM (fun final => Option.map (fun entry => final.set (next + 3) entry)
          (evalOp final (next + 3) (Op.mk .ret [next + 2] .bool [] [])))
        (Step.leaf ((store.set (next + 1) ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set
          (next + 2) ⟨.bool, value⟩))
      = some (.leaf (ended value)) := by
    intro value
    rw [Step.mapM, evalOp, Store.read_set_self, Option.map_some, Option.map_some,
      Option.map_some]
  have grew : ∀ value : Bool, Extends store (ended value) next := by
    intro value level below
    simp only [ended, Store.set, ite_eq_right (show level ≠ next + 3 by omega),
      ite_eq_right (show level ≠ next + 2 by omega), ite_eq_right (show level ≠ next + 1 by omega)]
  obtain ⟨measure, measureFound⟩ := integrate_literal
    (Step.branch (.rat literal.value.val) (.leaf (ended true)) (.leaf (ended false)))
    ⟨⟨_, rfl⟩, trivial, trivial⟩ 0 1
  have leaf : ∀ row ∈ measure.weights, row.1 = ended true ∨ row.1 = ended false := by
    intro row member
    rcases List.mem_append.mp (mem_integrate _ _ _ measureFound row member) with left | right
    · exact Or.inl (List.mem_singleton.mp left)
    · exact Or.inr (List.mem_singleton.mp right)
  have trueRow : ((true, Finite.NNTerm.ofNNRat literal.value) : Bool × Finite.NNTerm) ∈
      (Finite.Table.ofFinite (Finite.thresholdMeasure literal)).weights :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have falseRow : ((false, Finite.NNTerm.ofNNRat (Finite.IntervalLiteral.complement literal)) :
      Bool × Finite.NNTerm) ∈ (Finite.Table.ofFinite (Finite.thresholdMeasure literal)).weights :=
    List.mem_cons_self ..
  refine ⟨measure, ?_, ?_, ?_, ?_⟩
  · intro rest kernel runs
    refine ⟨_, ?_, Finite.Table.Same.refl _⟩
    rw [runOps]
    show ((symOps next (next + 1)
        [Op.mk .interval [] .unitInterval (rational literal.value.val) [],
          Op.mk .intervalLt [next, next + 1] .bool [] []] (Step.leaf store)).bind fun grown =>
          Step.mapM (fun final => Option.map (fun entry => final.set (next + 3) entry)
            (evalOp final (next + 3) (Op.mk .ret [next + 2] .bool [] []))) grown).bind
        (fun grown => (integrate (.rat 0) (.rat 1) grown).bind fun table =>
          Finite.bindTable? table fun final => runOps final (next + 4) rest) = _
    rw [tree, Option.bind_some, Step.mapM, wrote true, wrote false, Option.bind_some,
      Option.map_some, Option.bind_some, measureFound, Option.bind_some]
    exact Finite.bindTable?_of_rows _ kernel _ runs
  · intro row member
    rcases leaf row member with equal | equal <;> rw [equal]
    · exact grew true
    · exact grew false
  · intro row member
    rcases leaf row member with equal | equal
    · exact ⟨true, true, by rw [equal]; exact Store.read_set_self .., rfl, ⟨_, trueRow, rfl⟩⟩
    · exact ⟨false, false, by rw [equal]; exact Store.read_set_self .., rfl, ⟨_, falseRow, rfl⟩⟩
  · intro atStored atSemantic agreement
    have below : (atStored (ended true)).denote = (atSemantic true).denote :=
      agreement _ (grew true) true true ⟨_, trueRow, rfl⟩ (Store.read_set_self ..) rfl
    have above : (atStored (ended false)).denote = (atSemantic false).denote :=
      agreement _ (grew false) false false ⟨_, falseRow, rfl⟩ (Store.read_set_self ..) rfl
    have nonnegative : (0 : Rat) ≤ literal.value.val := literal.value.nonnegative
    have atMostOne : literal.value.val ≤ 1 := literal.at_most_one
    have cut : smaller (Finite.Term.rat 1).denote (Finite.Term.rat literal.value.val).denote =
        (Finite.Term.rat literal.value.val).denote :=
      smaller_right ((Dedekind.ofRat_le_iff _ _).mpr atMostOne)
    have rise : larger (Finite.Term.rat 0).denote (Finite.Term.rat literal.value.val).denote =
        (Finite.Term.rat literal.value.val).denote :=
      larger_right ((Dedekind.ofRat_le_iff _ _).mpr nonnegative)
    have first : width (Finite.Term.rat 0).denote (Finite.Term.rat literal.value.val).denote =
        (Finite.NNTerm.ofNNRat literal.value).denote := by
      apply NNReal.ext
      rw [width_rat nonnegative, show literal.value.val - 0 = literal.value.val from by
        first | simp | rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] | grind]
      rfl
    have second : width (Finite.Term.rat literal.value.val).denote (Finite.Term.rat 1).denote =
        (Finite.NNTerm.ofNNRat (Finite.IntervalLiteral.complement literal)).denote := by
      apply NNReal.ext
      rw [width_rat atMostOne]
      rfl
    rw [integral_integrate atStored _ _ _ measureFound, mass_branch, cut, rise, mass, mass,
      first, second]
    show NNReal.add (NNReal.mul _ (atStored (ended true)).denote)
        (NNReal.mul _ (atStored (ended false)).denote) =
      ((Finite.Table.mk
        [(false, Finite.NNTerm.ofNNRat (Finite.IntervalLiteral.complement literal)),
          (true, Finite.NNTerm.ofNNRat literal.value)]).integral atSemantic).denote
    rw [below, above, Finite.Table.integral_cons, Finite.Table.integral_cons,
      Finite.Table.integral_nil, NNReal.add_zero]
    exact NNReal.add_comm ..

/-! ### The decoder

`uniformValueTable?` reads a threshold tree as a tree of its own, `graph`: a
split at every threshold and the leaf's value at the bottom, integrated by the
same refinement `integrate` uses. `decodes_tree` builds it and relates it to the
tree the dialect's symbolic run grows.

The two trees need not have the same shape. A lowered `ite` runs both arms at
every leaf of the draw's tree, so the dialect splits wherever either arm
compares the draw, and the graph only where the arm taken does. What they share
is their value at every point of the draw's range: the dialect's leaf there reads
a value related to the graph's leaf there. `mass_at` turns that
into equal integrals, which is all `RelatedStores` asks.

A leaf is a weakening, so the dialect lowers it at the outer scope and runs it
from a store that never defines the draw, and `value_sound` covers it there. -/


theorem sound_of_value {context : Ctx} {ty : Ty} (value : context ⊢ ty) : Sound budget value :=
  value_sound value

theorem sound_of_args {context : Ctx} {types : List Ty} (arguments : Args context types) :
    Sound budget arguments :=
  value_sound arguments

/-- A weakened leaf the graph reads is the value underneath. The reader also
asks the checker to accept it, which the soundness proof never needs. -/
theorem uniformLeaf_weaken {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (pure : Native value) (environment : Env Finite.base context)
    {output : ty.denote Finite.base}
    (read : Finite.uniformLeaf environment (value.weaken .unitInterval) = some output) :
    output = value.eval Finite.base (Native.pure pure) environment := by
  unfold Finite.uniformLeaf at read
  rw [dropHead?_weaken] at read
  obtain ⟨dropped, found, read⟩ := Option.bind_eq_some_iff.mp read
  cases found
  rw [dite_eq_left (Native.pure pure)] at read
  split at read
  · exact (Option.some.inj read).symm
  · cases read

/-- A leaf the graph reads is the one-leaf tree's table over the same band. -/
theorem decoderLeaf_integrate {context : Ctx} {ty : Ty}
    (value : (context, 𝕀) ⊢ ty)
    (leaf : Finite.DrawFreeReader (.unitInterval :: context))
    (output : ty.denote Finite.base) (lower upper : Finite.Term)
    {table : Finite.Table (ty.denote Finite.base)}
    (read : ∀ other, leaf value = some other → other = output)
    (found : Finite.decoderLeaf value leaf lower upper = some table) :
    integrate lower upper (.leaf output) = some table := by
  rw [integrate]
  split
  · rename_i empty
    rw [decoderLeaf_of_empty _ _ empty] at found
    exact found
  · rename_i nonempty
    rw [decoderLeaf_of_nonempty _ _ nonempty] at found
    obtain ⟨other, readOther, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [read other readOther]
  · rename_i undecided
    rw [decoderLeaf_of_undecided _ _ undecided] at found
    cases found

/-- The comparison a threshold split lowers to, and the literal it compares
against, run from a single leaf: two operations that split it in two. -/
theorem symOps_threshold (draw next : Nat) (store : Store) (literal : IntervalLiteral) :
    symOps draw next
        [Op.mk .interval [] (ty% 𝕀) (rational literal.value.val) [],
          Op.mk .intervalLt [draw, next] (ty% 𝔹) [] []] (.leaf store) =
      some (.branch (.rat literal.value.val)
        (.leaf ((store.set next ⟨(ty% 𝕀), Finite.base.intervalLiteral literal⟩).set (next + 1)
          ⟨(ty% 𝔹), true⟩))
        (.leaf ((store.set next ⟨(ty% 𝕀), Finite.base.intervalLiteral literal⟩).set (next + 1)
          ⟨(ty% 𝔹), false⟩))) := by
  rw [symOps_cons, bindM_leaf,
    symOp_of_blind draw _ store next (fun l r a eq => absurd eq (by simp)),
    evalOp_interval, Option.map_some, Option.bind_some]
  show symOps draw (next + 1) [Op.mk .intervalLt [draw, next] .bool [] []]
      (Step.leaf (store.set next ⟨.unitInterval, Finite.base.intervalLiteral literal⟩)) = _
  rw [symOps_cons, bindM_leaf, symOp_of_draw, Store.read_set_self, Option.map_some,
    Option.bind_some, symOps_nil]
  rfl

/-- The `church.select` a lowered `ite` ends with, at a store where its flag and
the arm it selects are defined. -/
theorem evalOp_select {store : Store} {level flagLevel onTrue onFalse : Nat} {ty : Ty}
    {flag : Bool} {value : Value ty}
    (flagRead : store.read flagLevel (ty% 𝔹) = some flag)
    (valueRead : store.read (cond flag onTrue onFalse) ty = some value) :
    evalOp store level (.mk .select [flagLevel, onTrue, onFalse] ty [] []) =
      some ⟨ty, value⟩ := by
  simp only [evalOp]
  rw [flagRead]
  cases flag
  · show Option.map (fun value => (⟨ty, value⟩ : Entry)) (store.read onFalse ty) = _
    rw [show onFalse = cond false onTrue onFalse from rfl, valueRead]
    rfl
  · show Option.map (fun value => (⟨ty, value⟩ : Entry)) (store.read onTrue ty) = _
    rw [show onTrue = cond true onTrue onFalse from rfl, valueRead]
    rfl

/-- A threshold tree's lowering, run symbolically from one leaf, and the graph's
tree for the same value, agree at every point of the draw's range. -/
theorem decodes_tree {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (decodes : Decodes value) (pure : Native value) (environment : Env Finite.base context) :
    ∃ graph : Step (ty.denote Finite.base),
      (∀ (lower upper : Finite.Term) (table : Finite.Table (ty.denote Finite.base)),
        Finite.uniformValueTable? value (Finite.uniformLeaf environment) lower upper = some table →
          integrate lower upper graph = some table) ∧
      ∀ (scope : List Nat) (draw next : Nat) (store : Store),
        context.length ≤ scope.length → (∀ level ∈ scope, level < draw) → draw < next →
        Agrees scope environment store →
        (∀ op ∈ (emit budget value (draw :: scope) next).2.1, op.mnemonic ≠ .ret) ∧
        ∃ tree : Step Store,
          symOps draw next (emit budget value (draw :: scope) next).2.1 (.leaf store) = some tree ∧
          tree.Literal ∧
          (∀ leaf ∈ tree.leaves, Extends store leaf next ∧
            ∃ carried, leaf.read (emit budget value (draw :: scope) next).1 ty = some carried) ∧
          ∀ point, ∃ carried,
            (tree.at point).read (emit budget value (draw :: scope) next).1 ty = some carried ∧
            Related ty carried (graph.at point) := by
  induction decodes with
  | leaf inner =>
      have innerPure : Native inner :=
        (Phrase.lowered_rename inner (Renaming.weaken .unitInterval)).symm.trans pure
      refine ⟨.leaf (inner.eval Finite.base (Native.pure innerPure) environment), ?_, ?_⟩
      · intro lower upper table found
        rw [uniformValueTable?_weaken] at found
        exact decoderLeaf_integrate _ _ _ lower upper
          (fun _ read => uniformLeaf_weaken inner innerPure environment read) found
      · intro scope draw next store long fresh below agrees
        rw [emit_weaken]
        have absent : draw ∉ scope := fun member => Nat.lt_irrefl _ (fresh draw member)
        have outer : ∀ level ∈ scope, level < next :=
          fun level member => Nat.lt_trans (fresh level member) below
        obtain ⟨_, inert⟩ := emit_unread inner scope next draw long absent below
        obtain ⟨final, carried, ran, read, related, grown⟩ :=
          value_sound inner innerPure scope next store environment long outer agrees
        refine ⟨fun op member => (inert op member).2, .leaf final, ?_, trivial, ?_, ?_⟩
        · rw [symOps_of_blind draw _ (fun op member => (inert op member).1) store next, ran]
          rfl
        · intro leaf member
          simp only [Step.leaves, List.mem_cons, List.not_mem_nil, or_false] at member
          subst member
          exact ⟨grown, carried, read⟩
        · intro point
          exact ⟨carried, read, related⟩
  | @split literal below above _ _ belowIH aboveIH =>
      have belowPure : Native below := Ch.Pure.left (Ch.Pure.right pure)
      have abovePure : Native above := Ch.Pure.right (Ch.Pure.right pure)
      obtain ⟨belowGraph, belowTable, belowRun⟩ := belowIH belowPure
      obtain ⟨aboveGraph, aboveTable, aboveRun⟩ := aboveIH abovePure
      refine ⟨.branch (.rat literal.value.val) belowGraph aboveGraph, ?_, ?_⟩
      · intro lower upper table found
        have threshold : Finite.headSplit? (Finite.uniformLeaf environment)
            ((Phrase.var .head).intervalLt (.interval literal) :
              (context, 𝕀) ⊢ 𝔹) = some (.below (.rat literal.value.val)) := rfl
        simp only [Finite.uniformValueTable?_ite, threshold] at found
        rw [integrate]
        obtain ⟨answer, empty, found⟩ := Option.bind_eq_some_iff.mp found
        refine Option.bind_eq_some_iff.mpr ⟨answer, empty, ?_⟩
        cases answer
        · obtain ⟨cut, cutFound, found⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨first, firstFound, found⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨rise, riseFound, found⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨second, secondFound, found⟩ := Option.bind_eq_some_iff.mp found
          refine Option.bind_eq_some_iff.mpr ⟨cut, cutFound, ?_⟩
          refine Option.bind_eq_some_iff.mpr ⟨first, belowTable _ _ _ firstFound, ?_⟩
          refine Option.bind_eq_some_iff.mpr ⟨rise, riseFound, ?_⟩
          exact Option.bind_eq_some_iff.mpr ⟨second, aboveTable _ _ _ secondFound, found⟩
        · exact found
      · intro scope draw next store long fresh under agrees
        have longer : (Ty.unitInterval :: context).length ≤ (draw :: scope).length := by
          simpa using Nat.succ_le_succ long
        have bounded : ∀ (counter : Nat), draw < counter →
            ∀ level ∈ draw :: scope, level < counter := by
          intro counter above level member
          rcases List.mem_cons.mp member with rfl | tail
          · exact above
          · exact Nat.lt_trans (fresh level tail) above
        have belowEmitted := emit_scoped (budget := budget) below (draw :: scope) (next + 2) belowPure longer
          (bounded (next + 2) (by omega))
        have belowGrows := belowEmitted.growth
        have aboveEmitted := emit_scoped (budget := budget) above (draw :: scope)
          (emit budget below (draw :: scope) (next + 2)).2.2 abovePure longer
          (bounded _ (by omega))
        have aboveGrows := aboveEmitted.growth
        have shape :
            emit budget (Phrase.ite ((Phrase.var .head).intervalLt (.interval literal)) below above)
                (draw :: scope) next =
              ((emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.2,
                [Op.mk .interval [] .unitInterval (rational literal.value.val) [],
                  Op.mk .intervalLt [draw, next] .bool [] []] ++
                  ((emit budget below (draw :: scope) (next + 2)).2.1 ++
                    ((emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.1 ++
                      [Op.mk .select [next + 1, (emit budget below (draw :: scope) (next + 2)).1,
                        (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).1]
                        ty [] []])),
                (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.2
                  + 1) := by
          simp [emit, varIndex]
          rfl
        rw [shape]
        -- One arm of the split: everything after the comparison, run from one of
        -- its two leaves, reads the arm the leaf's flag selects.
        have arm : ∀ (flag : Bool) (start : Store), Agrees scope environment start →
            start.read (next + 1) .bool = some flag →
            (∀ op ∈ (emit budget below (draw :: scope) (next + 2)).2.1 ++
                ((emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.1 ++
                  [Op.mk .select [next + 1, (emit budget below (draw :: scope) (next + 2)).1,
                    (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).1]
                    ty [] []]), op.mnemonic ≠ .ret) ∧
            ∃ sub : Step Store,
              symOps draw (next + 2)
                  ((emit budget below (draw :: scope) (next + 2)).2.1 ++
                    ((emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.1 ++
                      [Op.mk .select [next + 1, (emit budget below (draw :: scope) (next + 2)).1,
                        (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).1]
                        ty [] []])) (.leaf start) = some sub ∧
              sub.Literal ∧
              (∀ leaf ∈ sub.leaves, Extends start leaf (next + 2) ∧
                ∃ carried, leaf.read
                  (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.2 ty
                    = some carried) ∧
              ∀ point, ∃ carried,
                (sub.at point).read
                  (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.2 ty
                    = some carried ∧
                Related ty carried ((cond flag belowGraph aboveGraph).at point) := by
          intro flag start startAgrees flagRead
          obtain ⟨belowQuiet, belowTree, belowRan, belowLiteral, belowLeaves, belowAt⟩ :=
            belowRun scope draw (next + 2) start long fresh (by omega) startAgrees
          -- The level each arm leaves its answer at, and the counters around them.
          have agreesAt : ∀ reached, Extends start reached (next + 2) →
              Agrees scope environment reached := fun reached grown =>
            agrees_of_extends
              (fun bound => scope_bounded long (fun level member =>
                Nat.lt_trans (fresh level member) (by omega : draw < next + 2)) bound)
              startAgrees grown
          have aboveQuiet := (aboveRun scope draw (emit budget below (draw :: scope) (next + 2)).2.2
            start long fresh (by omega) startAgrees).1
          refine ⟨?_, ?_⟩
          · intro op member
            rcases List.mem_append.mp member with inner | inner
            · exact belowQuiet op inner
            · rcases List.mem_append.mp inner with inner | inner
              · exact aboveQuiet op inner
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at inner
                subst inner
                exact fun equal => by cases equal
          -- Each leaf the first arm leaves grows the second arm and the select.
          have graft : ∀ reached ∈ belowTree.leaves, ∃ sub : Step Store,
              symOps draw (emit budget below (draw :: scope) (next + 2)).2.2
                  ((emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.1 ++
                    [Op.mk .select [next + 1, (emit budget below (draw :: scope) (next + 2)).1,
                      (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).1]
                      ty [] []]) (.leaf reached) = some sub ∧
                sub.Literal ∧
                ((∀ leaf ∈ sub.leaves,
                    Extends reached leaf (emit budget below (draw :: scope) (next + 2)).2.2 ∧
                    ∃ carried, leaf.read
                      (emit budget above (draw :: scope)
                        (emit budget below (draw :: scope) (next + 2)).2.2).2.2 ty = some carried) ∧
                  ∀ point, ∃ carried,
                    (sub.at point).read
                      (emit budget above (draw :: scope)
                        (emit budget below (draw :: scope) (next + 2)).2.2).2.2 ty = some carried ∧
                    cond flag
                      (reached.read (emit budget below (draw :: scope) (next + 2)).1 ty = some carried)
                      (Related ty carried (aboveGraph.at point))) := by
            intro reached member
            obtain ⟨reachedGrown, belowCarried, belowRead⟩ := belowLeaves reached member
            obtain ⟨_, aboveTree, aboveRan, aboveLiteral, aboveLeaves, aboveAt⟩ :=
              aboveRun scope draw (emit budget below (draw :: scope) (next + 2)).2.2 reached long fresh
                (by omega) (agreesAt reached reachedGrown)
            have flagAt : ∀ leaf ∈ aboveTree.leaves, leaf.read (next + 1) .bool = some flag := by
              intro leaf inside
              rw [read_of_extends (aboveLeaves leaf inside).1 (by omega),
                read_of_extends reachedGrown (by omega)]
              exact flagRead
            have chosen : ∀ leaf ∈ aboveTree.leaves, ∃ carried,
                leaf.read (cond flag (emit budget below (draw :: scope) (next + 2)).1
                  (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).1) ty
                    = some carried ∧
                cond flag
                  (reached.read (emit budget below (draw :: scope) (next + 2)).1 ty = some carried)
                  (∀ point, aboveTree.at point = leaf →
                    Related ty carried (aboveGraph.at point)) := by
              intro leaf inside
              cases flag with
              | true =>
                  refine ⟨belowCarried, ?_, belowRead⟩
                  rw [cond, read_of_extends (aboveLeaves leaf inside).1 belowEmitted.2.2]
                  exact belowRead
              | false =>
                  obtain ⟨carried, read⟩ := (aboveLeaves leaf inside).2
                  refine ⟨carried, read, fun point same => ?_⟩
                  obtain ⟨other, otherRead, related⟩ := aboveAt point
                  rw [same, read] at otherRead
                  cases otherRead
                  exact related
            obtain ⟨grown, selected, grownLeaves, grownAt⟩ :=
              symOps_blind_one draw
                (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).2.2
                (Op.mk .select [next + 1, (emit budget below (draw :: scope) (next + 2)).1,
                  (emit budget above (draw :: scope) (emit budget below (draw :: scope) (next + 2)).2.2).1]
                  ty [] [])
                (fun _ _ _ equal => by cases equal)
                aboveTree
                (fun leaf inside => by
                  obtain ⟨carried, read, _⟩ := chosen leaf inside
                  exact ⟨_, evalOp_select (flagAt leaf inside) read⟩)
            refine ⟨grown, ?_,
              symOps_blind_literal draw _ _ (fun _ _ _ equal => by cases equal) aboveLiteral selected,
              ?_, ?_⟩
            · rw [symOps_append draw _ _ _ _ _ aboveRan, ← aboveEmitted.2.1]
              exact selected
            · intro leaf inside
              obtain ⟨source, sourceIn, entry, found, rfl⟩ := grownLeaves leaf inside
              obtain ⟨carried, read, _⟩ := chosen source sourceIn
              rw [evalOp_select (flagAt source sourceIn) read] at found
              cases found
              exact ⟨extends_trans aboveGrows (aboveLeaves source sourceIn).1
                  (extends_set source _ _),
                carried, Store.read_set_self _ _ _ _⟩
            · intro point
              obtain ⟨entry, found, equal⟩ := grownAt point
              have sourceIn := Step.at_mem_leaves point aboveTree
              obtain ⟨carried, read, holds⟩ := chosen (aboveTree.at point) sourceIn
              rw [evalOp_select (flagAt _ sourceIn) read] at found
              cases found
              refine ⟨carried, by rw [equal]; exact Store.read_set_self _ _ _ _, ?_⟩
              cases flag with
              | true => exact holds
              | false => exact holds point rfl
          obtain ⟨sub, grownRan, grownLeaves, grownAt⟩ :=
            bindM_exists _ _ belowTree graft
          refine ⟨sub, ?_, ?_, ?_, ?_⟩
          · rw [symOps_append draw _ _ _ _ _ belowRan, ← belowEmitted.2.1,
              symOps_graft]
            exact grownRan
          · refine bindM_literal _ belowTree belowLiteral (fun source member other found => ?_) sub
              grownRan
            obtain ⟨grafted, graftedRan, literal, _⟩ := graft source member
            rw [graftedRan] at found
            cases found
            exact literal
          · intro leaf inside
            obtain ⟨source, sourceIn, _, _, ⟨_, leaves, _⟩, leafIn⟩ := grownLeaves leaf inside
            obtain ⟨grown, carried, read⟩ := leaves leaf leafIn
            exact ⟨extends_trans belowGrows (belowLeaves source sourceIn).1 grown,
              carried, read⟩
          · intro point
            obtain ⟨inner, _, ⟨_, _, innerAt⟩, equal⟩ := grownAt point
            obtain ⟨carried, read, holds⟩ := innerAt point
            refine ⟨carried, by rw [equal]; exact read, ?_⟩
            cases flag with
            | true =>
                obtain ⟨other, otherRead, related⟩ := belowAt point
                rw [holds] at otherRead
                cases otherRead
                exact related
            | false => exact holds
        -- The two leaves the comparison makes, and the arm each selects.
        have trueRead : ((store.set next ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set (next + 1)
            ⟨.bool, true⟩).read (next + 1) .bool = some true := Store.read_set_self _ _ _ _
        have falseRead : ((store.set next ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set (next + 1)
            ⟨.bool, false⟩).read (next + 1) .bool = some false := Store.read_set_self _ _ _ _
        have grownBy : ∀ flag : Bool, Extends store
            ((store.set next ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set (next + 1) ⟨.bool, flag⟩) next :=
          fun flag => extends_trans (Nat.le_succ next) (extends_set store next _)
            (extends_set _ (next + 1) _)
        have agreesBy : ∀ flag : Bool, Agrees scope environment
            ((store.set next ⟨.unitInterval, Finite.base.intervalLiteral literal⟩).set (next + 1) ⟨.bool, flag⟩) :=
          fun flag => agrees_of_extends
            (fun bound => scope_bounded long (fun level member =>
              Nat.lt_trans (fresh level member) under) bound) agrees (grownBy flag)
        obtain ⟨quiet, trueSub, trueRan, trueLiteral, trueLeaves, trueAt⟩ :=
          arm true _ (agreesBy true) trueRead
        obtain ⟨_, falseSub, falseRan, falseLiteral, falseLeaves, falseAt⟩ :=
          arm false _ (agreesBy false) falseRead
        refine ⟨?_, .branch (.rat literal.value.val) trueSub falseSub, ?_,
          ⟨⟨_, rfl⟩, trueLiteral, falseLiteral⟩, ?_, ?_⟩
        · intro op member
          rcases List.mem_append.mp member with inner | inner
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at inner
            rcases inner with rfl | rfl <;> exact fun equal => by cases equal
          · exact quiet op inner
        · rw [symOps_append draw _ _ _ _ _ (symOps_threshold draw next store literal),
            show next + Op.levelsOf
                [Op.mk .interval [] .unitInterval (rational literal.value.val) [],
                  Op.mk .intervalLt [draw, next] .bool [] []] = next + 2 from rfl,
            symOps_graft, bindM_branch, bindM_leaf, bindM_leaf, trueRan, falseRan]
          rfl
        · intro leaf inside
          simp only [Step.leaves, List.mem_append] at inside
          rcases inside with inner | inner
          · obtain ⟨grown, carried, read⟩ := trueLeaves leaf inner
            exact ⟨extends_trans (by omega) (grownBy true) grown, carried, read⟩
          · obtain ⟨grown, carried, read⟩ := falseLeaves leaf inner
            exact ⟨extends_trans (by omega) (grownBy false) grown, carried, read⟩
        · intro point
          by_cases under : Dedekind.lt point (Finite.Term.rat literal.value.val).denote
          · simp only [Step.at, ite_eq_left under]
            exact trueAt point
          · simp only [Step.at, ite_eq_right under]
            exact falseAt point

/-- The decoder clause, as the soundness clause of the bind that reaches it: a
draw, a threshold tree's operations, and the `church.ret` that closes the
draw's grade boundary, against the graph's decoded table. -/
@[trust_claim] theorem sound_decoder {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (decodes : Decodes value) (pure : Native value)
    (scope : List Nat) (next : Nat) (store : Store) (environment : Env Finite.base context)
    (mu : Finite.Table (ty.denote Finite.base))
    (long : context.length ≤ scope.length) (fresh : ∀ level ∈ scope, level < next)
    (agrees : Agrees scope environment store)
    (found : Finite.uniformValueTable? value (Finite.uniformLeaf environment) (.rat 0) (.rat 1) =
      some mu) :
    ∃ measure : Finite.Table Store,
      (∀ (rest : List Op) (kernel : Store → Finite.Table Store),
        (∀ row ∈ measure.weights,
          runOps row.1 (next + Op.levelsOf
            (emit budget (Phrase.bind (Phrase.prim .uniform .argsNil) (Phrase.ret value))
              scope next).2.1) rest = some (kernel row.1)) →
        ∃ ran, runOps store next
            ((emit budget (Phrase.bind (Phrase.prim .uniform .argsNil) (Phrase.ret value))
              scope next).2.1 ++ rest) = some ran ∧
          Finite.Table.Same ran (Finite.Table.bind measure kernel)) ∧
      (∀ row ∈ measure.weights, Extends store row.1 next) ∧
      Reaches ty (emit budget (Phrase.bind (Phrase.prim .uniform .argsNil) (Phrase.ret value))
        scope next).1 measure mu ∧
      RelatedStores ty (emit budget (Phrase.bind (Phrase.prim .uniform .argsNil) (Phrase.ret value))
        scope next).1 (fun mid => Extends store mid next) measure mu := by
  obtain ⟨graph, table, run⟩ := decodes_tree (budget := budget) decodes pure environment
  have graphFound := table _ _ mu found
  obtain ⟨quiet, tree, ran, literal, leaves, pointwise⟩ :=
    run scope next (next + 1) store long fresh (Nat.lt_succ_self next) agrees
  have longer : (Ty.unitInterval :: context).length ≤ (next :: scope).length := by
    simpa using Nat.succ_le_succ long
  have emitted := emit_scoped (budget := budget) value (next :: scope) (next + 1) pure longer
    (fun level member => by
      rcases List.mem_cons.mp member with rfl | tail
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (fresh level tail))
  -- The `church.ret` closing the boundary writes every leaf's answer at its level.
  obtain ⟨closed, closedRan, closedLeaves, closedAt⟩ :=
    symOps_blind_one next (emit budget value (next :: scope) (next + 1)).2.2
      (Op.mk .ret [(emit budget value (next :: scope) (next + 1)).1] ty [] [])
      (fun _ _ _ equal => by cases equal)
      tree
      (fun leaf inside => by
        obtain ⟨_, carried, read⟩ := leaves leaf inside
        exact ⟨⟨ty, carried⟩, by simp [evalOp, read]⟩)
  have closedLiteral : closed.Literal :=
    symOps_blind_literal next _ _ (fun _ _ _ equal => by cases equal) literal closedRan
  obtain ⟨measure, measureFound⟩ := integrate_literal closed closedLiteral 0 1
  have mapped : tree.mapM (fun final =>
      (evalOp final (emit budget value (next :: scope) (next + 1)).2.2
        (Op.mk .ret [(emit budget value (next :: scope) (next + 1)).1] ty [] [])).map fun entry =>
          final.set (emit budget value (next :: scope) (next + 1)).2.2 entry) = some closed := by
    have unwrap : ∀ (level : Nat) (grown : Option (Step Store)),
        grown.bind (fun tree => symOps next level [] tree) = grown :=
      fun _ grown => by cases grown <;> rfl
    rw [symOps_cons, unwrap] at closedRan
    rw [mapM_eq_bindM, ← closedRan]
    congr 1
    funext final
    rw [symOp_of_blind next _ final _ (fun _ _ _ equal => by cases equal), Option.map_map]
    rfl
  -- What each leaf of the closed tree reads at the boundary.
  have closedRead : ∀ point, ∃ carried,
      (closed.at point).read (emit budget value (next :: scope) (next + 1)).2.2 ty = some carried ∧
      Related ty carried (graph.at point) := by
    intro point
    obtain ⟨entry, entryFound, equal⟩ := closedAt point
    obtain ⟨carried, read, related⟩ := pointwise point
    simp [evalOp, read] at entryFound
    subst entryFound
    exact ⟨carried, by rw [equal]; exact Store.read_set_self _ _ _ _, related⟩
  have closedGrown : ∀ leaf ∈ closed.leaves, Extends store leaf next := by
    intro leaf inside
    obtain ⟨source, sourceIn, entry, _, rfl⟩ := closedLeaves leaf inside
    exact extends_trans (Nat.le_trans (Nat.le_succ next) emitted.growth)
      (fun level below => (leaves source sourceIn).1 level (Nat.lt_succ_of_lt below))
      (extends_set source _ entry)
  have counted : (emit budget value (next :: scope) (next + 1)).2.2 =
      next + 1 + Op.levelsOf (emit budget value (next :: scope) (next + 1)).2.1 := emitted.2.1
  refine ⟨measure, ?_, ?_, ?_, ?_⟩
  · intro rest kernel each
    refine ⟨_, ?_, Finite.Table.Same.refl _⟩
    have shape : (emit budget (Phrase.bind (Phrase.prim .uniform .argsNil) (Phrase.ret value))
        scope next).2.1 =
        Op.mk .uniform [] .unitInterval [] [] ::
          ((emit budget value (next :: scope) (next + 1)).2.1 ++
            [Op.mk .ret [(emit budget value (next :: scope) (next + 1)).1] ty [] []]) := by
      simp [emit]
    have levels : next + Op.levelsOf (emit budget (Phrase.bind (Phrase.prim .uniform .argsNil)
        (Phrase.ret value)) scope next).2.1 = (emit budget value (next :: scope) (next + 1)).2.2 + 1 := by
      rw [shape, counted, Op.levelsOf, Op.levelsOf_append, levelsOf_singleton]
      show next + (1 + 0 + _) = _
      omega
    rw [levels] at each
    rw [shape, List.cons_append, List.append_assoc, List.singleton_append,
      runOps_uniform store next [] _ _ _ _ (splitRet_append _ rest rfl _ quiet),
      ← counted, ran, Option.bind_some, mapped, Option.bind_some, measureFound, Option.bind_some]
    exact Finite.bindTable?_of_rows _ kernel _ each
  · intro row member
    exact closedGrown row.1 (mem_integrate closed _ _ measureFound row member)
  · intro row member
    obtain ⟨point, low, high, equal⟩ := mem_integrate_at closed _ _ measureFound row member
    obtain ⟨carried, read, related⟩ := closedRead point
    exact ⟨carried, graph.at point, by rw [← equal]; exact read, related,
      supported_at graph _ _ graphFound point low high⟩
  · intro atStored atSemantic agreement
    rw [integral_integrate atStored closed _ _ measureFound,
      integral_integrate atSemantic graph _ _ graphFound]
    refine mass_at _ _ graph closed _ _ fun point low high => ?_
    obtain ⟨carried, read, related⟩ := closedRead point
    exact agreement _ (closedGrown _ (Step.at_mem_leaves point closed)) carried _
      (supported_at graph _ _ graphFound point low high) read related

/-- The graph reads a threshold tree's bind through its decoder clause: the
tree is not the flip its first clause matches, because a weakened leaf cannot
compare the draw and a split is an `ite`. -/
theorem uniformBindTable?_tree {context : Ctx} {ty : Ty}
    {value : (context, 𝕀) ⊢ ty} (decodes : Decodes value)
    (environment : Env Finite.base context) :
    Finite.uniformBindTable? (Phrase.prim .uniform .argsNil) (Phrase.ret value) environment =
      Finite.uniformValueTable? value (Finite.uniformLeaf environment) (.rat 0) (.rat 1) := by
  cases decodes with
  | leaf inner =>
      cases ty
      case bool =>
        cases inner
        case binary left _ op =>
          cases op
          case intervalLt => cases left <;> rfl
          all_goals rfl
        all_goals rfl
      all_goals rfl
  | split _ _ _ => cases ty <;> rfl

end RePPL.Choir
