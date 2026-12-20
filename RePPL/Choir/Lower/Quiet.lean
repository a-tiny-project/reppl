module

public import RePPL.Choir.Lower.Wellformed
public import RePPL.Choir.Dialect.Read
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Lower.Quiet

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

variable {budget : Dialect.Loops}

theorem rational?_rational (value : Rat) :
    Dialect.Read.rational? (rational value) = some value := by
  simp [Dialect.Read.rational?, rational, Dialect.Read.attribute?, Dialect.Attr.int?,
    Int.toNat_natCast, Rat.mkRat_self, value.den_nz]

theorem rational?_rationalAttr (value : Rat) : (rationalAttr value).rational? = some value := by
  simp [Dialect.Attr.rational?, rationalAttr, Int.toNat_natCast, Rat.mkRat_self, value.den_nz]

theorem readAxisList?_axisListAttr : (axes : List Nat) →
    Dialect.Read.readAxisList? (axisListAttr axes) = some axes
  | [] => rfl
  | axis :: rest => by
      simp only [axisListAttr, Dialect.Read.readAxisList?, List.map_cons, List.foldr_cons]
      have tail := readAxisList?_axisListAttr rest
      simp only [axisListAttr, Dialect.Read.readAxisList?] at tail
      rw [tail]
      simp

theorem dotGeneralSpec?_attrs (spec : DotGeneralSpec) :
    Dialect.Read.dotGeneralSpec? (dotGeneralAttrs spec) = some spec := by
  cases spec with
  | mk lhsBatch rhsBatch lhsContract rhsContract =>
      simp [Dialect.Read.dotGeneralSpec?, dotGeneralAttrs, Dialect.Read.attribute?,
        readAxisList?_axisListAttr]

@[trust_claim] theorem readCoordinates_indexCoordinates :
    (shape : Shape) →
      (value : Shape.Index shape) →
      Dialect.Read.readCoordinates shape
          ((indexCoordinates shape value).map fun (n : Nat) => Dialect.Attr.int (n : Int)) =
        some value
  | [], () => rfl
  | extent :: rest, (coordinate, tail) => by
      simp only [indexCoordinates, List.map_cons, Dialect.Read.readCoordinates, Int.natCast_nonneg,
        ↓reduceDIte, ↓reduceIte, Int.toNat_natCast, coordinate.isLt,
        readCoordinates_indexCoordinates rest tail, Option.map_some]

@[trust_claim] theorem readTensorWith_array {α : Type} (leaf : Dialect.Attr → Option α)
    {extent : Nat} {rest : Shape} (items : List Dialect.Attr)
    (rows : Fin extent → Shape.Index rest → α) (length : items.length = extent)
    (read : ∀ coordinate : Fin extent,
      Dialect.Read.readTensorWith leaf rest (items[coordinate.val]'(length ▸ coordinate.isLt)) =
        some (rows coordinate)) :
    Dialect.Read.readTensorWith leaf (extent :: rest) (.array items) = some fun index =>
      rows index.1 index.2 := by
  have every : ∀ coordinate : Fin extent,
      (Dialect.Read.readTensorWith leaf rest
        (items[coordinate.val]'(length ▸ coordinate.isLt))).isSome := fun coordinate => by
    rw [read coordinate]; rfl
  unfold Dialect.Read.readTensorWith
  rw [dite_eq_left length, dite_eq_left every]
  congr 1
  funext index
  exact congrFun (Option.some.inj ((Option.some_get (every index.1)).trans (read index.1))) index.2

@[trust_claim] theorem readTensorWith_attributes {α β : Type} (encode : α → Dialect.Attr)
    (read : Dialect.Attr → Option β) (relation : β → α → Prop)
    (each : ∀ value, ∃ stored, read (encode value) = some stored ∧ relation stored value) :
    (shape : Shape) →
      (value : Shape.Curried shape α) →
      ∃ table,
        Dialect.Read.readTensorWith read shape (tensorAttributes encode shape value) = some table ∧
          ∀ index, relation (table index) (value.apply index)
  | [], value => by
      obtain ⟨stored, read, related⟩ := each value
      exact ⟨fun _ => stored,
        by simp only [tensorAttributes, Dialect.Read.readTensorWith, read, Option.map_some],
        fun _ => related⟩
  | extent :: rest, tensor => by
      have rows := fun coordinate : Fin extent =>
        readTensorWith_attributes encode read relation each rest (tensor coordinate)
      refine ⟨fun index => Classical.choose (rows index.1) index.2, ?_,
        fun index => (Classical.choose_spec (rows index.1)).2 index.2⟩
      simp only [tensorAttributes]
      exact readTensorWith_array read _ (fun coordinate => Classical.choose (rows coordinate))
        (by simp) (fun coordinate => by
          simp only [List.getElem_map, List.getElem_finRange]
          exact (Classical.choose_spec (rows coordinate)).1)

def _root_.RePPL.Choir.Lower.Quiet (op : Dialect.Op) : Prop := op.mnemonic.effect.quiet = true

def Quieted : (judgment : Judgment) → List Dialect.Op → Prop
  | .val _, ops => ∀ op ∈ ops, Quiet op
  | .args _, ops => ∀ op ∈ ops, Quiet op
  | .code _ _, _ => True

theorem quiet_mk {mnemonic : Dialect.Mnemonic} {operands : List Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)} {regions : List Dialect.Region}
    (fine : mnemonic.effect.quiet = true) :
    Quiet (.mk mnemonic operands result attributes regions) :=
  fine

theorem emit_quiet [Fusion.Fusions] :
    {context : Ctx} →
      {judgment : Judgment} →
      (phrase : Phrase context judgment) →
      ∀ (scope : List Nat) (next : Nat),
        Quieted judgment (emitUnchecked budget phrase scope next).2.1 := by
  intro context judgment phrase
  induction phrase with
  | ret _ _
  | prim _ _ _
  | lift _ _
  | bind _ _ _ _
  | score _
  | superpose _ _ _
  | mem _ _ _
  | memRec _ _ _ _ _ _
  | sumCases _ _ _ _ _ _
  | vmap _ _ _ _
  | force _
  | promote _
  | fail
  | fix _ _
  | rankFix _ _ _ _
  | foldM _ _ _
  | normalizeTotal _ =>
      intro _ _; trivial
  | var _ | argsNil | thunk _ _ =>
      intro scope next op member
      simp [choir_emit, outside] at member
  | literal form value =>
      intro scope next op member
      cases form with
      | index shape =>
          simp only [choir_emit, literalOps, List.mem_append, List.mem_map,
            List.mem_singleton] at member
          rcases member with ⟨_, _, rfl⟩ | rfl
          · exact quiet_mk (by decide)
          · exact quiet_mk (by decide)
      | bool | nat | atom | tensor =>
          simp only [choir_emit, literalOps, List.mem_cons, List.not_mem_nil, or_false] at member
          subst member
          exact quiet_mk (by decide)
      | real domain =>
          simp only [choir_emit, literalOps, List.mem_cons, List.not_mem_nil, or_false] at member
          subst member
          exact quiet_mk (by cases domain <;> decide)
  | unit =>
      intro scope next op member
      simp only [choir_emit, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      exact quiet_mk (by decide)
  | nullary op =>
      intro scope next op' member
      cases op with
      | pi =>
          simp only [choir_emit, nullaryOps, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl <;> exact quiet_mk (by decide)
      | positions shape =>
          simp only [choir_emit, nullaryOps, List.mem_cons, List.not_mem_nil, or_false] at member
          subst member
          exact quiet_mk (by decide)
  | lam _ childIH | tabulate _ childIH =>
      intro scope next op member
      simp only [choir_emit, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member
      exact quiet_mk (by decide)
  | projectFirst _ childIH
  | projectSecond _ childIH
  | inl _ childIH
  | inr _ childIH
  | roll _ childIH
  | unroll _ _ childIH
  | unary _ _ childIH
  | reduce _ _ _ childIH =>
      intro scope next op member
      simp only [choir_emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with child | rfl
      · exact childIH _ _ _ child
      · exact quiet_mk
          (by
            first | decide | cases ‹Reduction› <;> decide | cases ‹UnaryOp _ _› <;> simp [Dialect.Mnemonic.unary])
  | fold _ _ _ leftIH rightIH
  | atomEq _ _ leftIH rightIH
  | pair _ _ leftIH rightIH
  | app _ _ leftIH rightIH
  | indexEq _ _ leftIH rightIH
  | indexArith _ _ _ leftIH rightIH
  | binary _ _ _ leftIH rightIH
  | tensorIndex _ _ leftIH rightIH
  | dotGeneral _ _ _ _ _ leftIH rightIH =>
      intro scope next op member
      simp only [choir_emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with (left | right) | rfl
      · exact leftIH _ _ _ left
      · exact rightIH _ _ _ right
      · exact quiet_mk
          (by
            first | decide | cases ‹BinaryOp _ _ _› <;> simp [Dialect.Mnemonic.binary] | cases ‹IndexArith› <;> decide)
  | ite _ _ _ conditionIH trueIH falseIH
  | scatterAdd _ _ _ _ conditionIH trueIH falseIH =>
      intro scope next op member
      simp only [choir_emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with ((condition | yes) | no) | rfl
      · exact conditionIH _ _ _ condition
      · exact trueIH _ _ _ yes
      · exact falseIH _ _ _ no
      · exact quiet_mk (by decide)
  | valueSumCases _ _ _ scrutineeIH leftIH rightIH =>
      intro scope next op member
      simp only [choir_emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with scrutinee | rfl
      · exact scrutineeIH _ _ _ scrutinee
      · exact quiet_mk (by decide)
  | argsCons _ _ firstIH restIH =>
      intro scope next op member
      simp only [choir_emit, List.mem_append] at member
      rcases member with first | rest
      · exact firstIH _ _ _ first
      · exact restIH _ _ _ rest

end RePPL.Choir.Lower.Quiet
