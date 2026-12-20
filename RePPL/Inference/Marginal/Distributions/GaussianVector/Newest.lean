module

public import RePPL.Inference.Marginal.Distributions.GaussianVector.Grow
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Meta.Kernel

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.GaussianVector

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.Frame.Extend.Reading (parentFirst childFirst parentFirst_apply
  childFirst_apply flips_of_reading)
open RePPL.Distributions.GaussianVector.Update (ObservationTy frontWordFn frontWordFn_eval
  reverseAlongFn reverseAlongFn_eval canonFn canonFn_eval canonFrom canonFrom_cons
  canonFrom_of_triangular canon_triangular canonFrom_triangular canonFrom_positive length_canonFrom
  toRow_positive toNetwork length_toNetwork permuteRow)
open RePPL.Distributions.GaussianVector.Network (RowTy networkDraw drawStep)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier rowCarrier toRow toRows
  realList_measurable reals_measurable readReals readReals_measurable)
open RePPL.Distributions.Functions.List (reals realList realList_reals reals_realList appendFn takeAlongFn
  dropAlongFn appendFn_eval takeAlongFn_eval dropAlongFn_eval combineFn combineFn_reals snocFn snocFn_reals)
open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_embed toAtomic_measurable)
open RePPL.Ch.Meaning.Retry.WithinKernel (lawMeasure_unit)
open Probability.Analysis.Gaussian (Row Network blockWord frontWord permute permute_blockWord
  permute_measurable permute_map_add permute_cons swapAt take_measurable drop_measurable append_measurable
  entry entry_concat_length Triangular TriangularFrom reverseFirst reverseSecond reverseRows
  reverseRows_split Row.swapColumns pairSlope pairVariance pairVariance_positive pairGain combine)
open RePPL.Ch.Meaning.Retry.Kernel (lawMeasure_bind_reading)

section Word

variable {c : Ctx}

ch def succAllFn over c ⊢ List ℕ → List ℕ :=
  fun places => foldr (fun place more => (place + 1) :: more) [] places

ch def blockWordFn over c {α β : Ty} ⊢ List α → List β → List ℕ :=
  fun front back =>
    foldr (fun moved rest => appendFn (frontWordFn front) (succAllFn rest)) [] back

ch def splitAlongFn over c {α β : Ty} ⊢ List β → List α → List α × List α :=
  fun budget values =>
    (foldr
      (fun spent rest left =>
        match listView left with
        | inl _ => ([], [])
        | inr cell =>
            let after := rest cell.2
            (cell.1 :: after.1, after.2))
      (fun left => ([], left))
      budget : List α → List α × List α) values

ch def bubbleFrontFn over c {α : Ty} ⊢ List α → ℕ → List RowTy → List RowTy :=
  fun old =>
    foldr
      (fun spent inner position acc =>
        RePPL.Distributions.GaussianVector.Moves.reverseAtFn position (inner (position + 1) acc))
      (fun position acc => acc)
      old

ch def turnBlockFn over c {α β : Ty} ⊢ List α → List β → List RowTy → List RowTy :=
  fun old kept rows =>
    (foldr
      (fun moved rest offset current =>
        rest (offset + 1) (bubbleFrontFn old offset current))
      (fun offset current => current)
      kept : ℕ → List RowTy → List RowTy) 0 rows

variable (env : Env base c)

theorem splitAlongFn_eval {α β : Ty} (pure : Pure (splitAlongFn (c := c) (α := α) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list α).denote base) :
    denoteDecode base α ((splitAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values).1 =
      (denoteDecode base α values).take (denoteDecode base β budget).length ∧
    denoteDecode base α ((splitAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values).2 =
      (denoteDecode base α values).drop (denoteDecode base β budget).length := by
  revert pure
  unfold splitAlongFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue]
  have walk : ∀
      (step : β.denote base →
        ((Ty.list α).denote base → (Ty.list α).denote base × (Ty.list α).denote base) →
        (Ty.list α).denote base → (Ty.list α).denote base × (Ty.list α).denote base)
      (finish : (Ty.list α).denote base → (Ty.list α).denote base × (Ty.list α).denote base)
      (stepNil : ∀ spent rest left, denoteDecode base α left = [] →
        denoteDecode base α (step spent rest left).1 = [] ∧
        denoteDecode base α (step spent rest left).2 = [])
      (stepCons : ∀ spent rest left value more, denoteDecode base α left = value :: more →
        denoteDecode base α (step spent rest left).1 =
          value :: denoteDecode base α (rest (denoteEncode base α more)).1 ∧
        denoteDecode base α (step spent rest left).2 =
          denoteDecode base α (rest (denoteEncode base α more)).2)
      (finished : ∀ left,
        denoteDecode base α (finish left).1 = [] ∧
        denoteDecode base α (finish left).2 = denoteDecode base α left)
      (list : List (β.denote base)) (vals : (Ty.list α).denote base),
        denoteDecode base α (list.foldr step finish vals).1 =
          (denoteDecode base α vals).take list.length ∧
        denoteDecode base α (list.foldr step finish vals).2 =
          (denoteDecode base α vals).drop list.length := by
    intro step finish stepNil stepCons finished list
    induction list with
    | nil =>
        intro vals
        simp only [List.foldr_nil, List.length_nil, List.take_zero, List.drop_zero]
        exact finished vals
    | cons spent list held =>
        intro vals
        rw [List.foldr_cons, List.length_cons]
        cases listed : denoteDecode base α vals with
        | nil =>
            simp only [List.take_nil, List.drop_nil]
            exact stepNil spent (list.foldr step finish) vals listed
        | cons value more =>
            have h := stepCons spent (list.foldr step finish) vals value more listed
            have next := held (denoteEncode base α more)
            rw [denoteDecode_encode] at next
            rw [h.1, h.2, next.1, next.2]
            simp only [List.take_succ_cons, List.drop_succ_cons, and_self]
  refine walk _ _ ?_ ?_ ?_ (denoteDecode base β budget) values
  · intro spent rest left listed
    simp only [listed, denoteDecode_encode, and_self]
  · intro spent rest left value more listed
    simp only [listed, denoteDecode_encode, and_self]
  · intro left
    simp only [denoteDecode_encode, and_self]

theorem splitAlongFn_fst_eval {α β : Ty} (pure : Pure (splitAlongFn (c := c) (α := α) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list α).denote base) :
    denoteDecode base α ((splitAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values).1 =
      (denoteDecode base α values).take (denoteDecode base β budget).length :=
  (splitAlongFn_eval env pure budget values).1

theorem splitAlongFn_snd_eval {α β : Ty} (pure : Pure (splitAlongFn (c := c) (α := α) (β := β)))
    (budget : (Ty.list β).denote base) (values : (Ty.list α).denote base) :
    denoteDecode base α ((splitAlongFn (c := c) (α := α) (β := β)).eval base pure env budget values).2 =
      (denoteDecode base α values).drop (denoteDecode base β budget).length :=
  (splitAlongFn_eval env pure budget values).2

theorem succAllFn_eval (pure : Pure (succAllFn (c := c))) (places : (Ty.list .nat).denote base) :
    denoteDecode base .nat ((succAllFn (c := c)).eval base pure env places) =
      List.map Nat.succ (denoteDecode base .nat places) := by
  revert pure
  unfold succAllFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.right (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue]
  induction denoteDecode base .nat places with
  | nil => simp only [List.foldr_nil, denoteDecode_encode, List.map_nil]
  | cons place places held =>
      rw [List.foldr_cons, denoteDecode_encode, held]
      rfl

theorem blockWordFn_eval {α β : Ty} (pure : Pure (blockWordFn (c := c) (α := α) (β := β)))
    (front : (Ty.list α).denote base) (back : (Ty.list β).denote base) :
    denoteDecode base .nat
        ((blockWordFn (c := c) (α := α) (β := β)).eval base pure env front back) =
      blockWord (denoteDecode base α front).length (denoteDecode base β back).length := by
  revert pure
  unfold blockWordFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.right (Pure.right (Pure.right (Pure.right pure))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_nilValue]
  induction denoteDecode base β back with
  | nil => simp only [List.foldr_nil, denoteDecode_encode, List.length_nil, blockWord]
  | cons moved back held =>
      rw [List.foldr_cons, appendFn_eval, frontWordFn_eval, succAllFn_eval, held]
      rfl

end Word

theorem relate_of_rows (rows : Law.Rows) (network : Network)
    (same : rows.map toRow = network.rows) : Law.relate rows = network.law := by
  have shaped : (toNetwork rows).rows = network.rows := by
    change canonFrom 0 (rows.map toRow) = _
    rw [same]
    apply canonFrom_of_triangular
    intro index row found
    exact (network.triangular index row found).trans (Nat.zero_add index).symm
  unfold Law.relate Network.law
  rw [shaped]

theorem relate_turned (word : List Nat) (rows turned : Law.Rows)
    (same : turned.map toRow = ((toNetwork rows).reverseAlong word).rows) :
    (Law.relate rows).map (permute word) (permute_measurable word) = Law.relate turned := by
  rw [relate_of_rows turned _ same]
  exact Network.reverse_along (toNetwork rows) word

@[reducible] ch def newestOf (block : List (ℝ × (List ℝ × ℝ>0))) (nodes : List ℝ) ⊢ List ℝ :=
  dropAlongFn (dropAlongFn block nodes) nodes

@[reducible] ch def newestDraw (block : List (ℝ × (List ℝ × ℝ>0))) (nodes : List ℝ) ⊢
    Prob (List ℝ) := do
  return dropAlongFn (dropAlongFn block nodes) nodes

@[reducible] ch def newestRows (block : List (ℝ × (List ℝ × ℝ>0)))
    (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢
    List (ℝ × (List ℝ × ℝ>0)) × List (ℝ × (List ℝ × ℝ>0)) :=
  let current := rows
  let split := splitAlongFn (α := RowTy) (β := RowTy)
  let parts := split block current
  split parts.1 (turnBlockFn parts.2 parts.1 (canonFn current))

@[reducible] ch def olderOf (given : List (ℝ × (List ℝ × ℝ>0)) × List ℝ) (turned : List ℝ) ⊢
    List ℝ :=
  appendFn (dropAlongFn given.2 turned) given.2

def olderDraw : Code [.product Rows Nodes] .prob Nodes :=
  ch% given ⊢ do
    let turned ← blockDraw given.2 given.1
    return olderOf given turned

theorem newestOf_pure : Pure newestOf := rfl

theorem newestRows_pure : Pure newestRows := rfl

theorem newestOf_safe : Safe newestOf Measure.Set.univ := Safe.of_pure newestOf_pure _

theorem newestDraw_safe : Safe newestDraw Measure.Set.univ := Safe.ret newestOf_safe

theorem newestRows_safe : Safe newestRows Measure.Set.univ := Safe.of_pure newestRows_pure _

example : newestDraw = Phrase.ret newestOf := rfl

theorem olderOf_pure : Pure olderOf := rfl

theorem olderOf_safe : Safe olderOf Measure.Set.univ := Safe.of_pure olderOf_pure _

theorem olderFirst_safe :
    Safe (blockDraw (c := [.product Rows Nodes]) (.projectSecond (.var .head))
      (.projectFirst (.var .head))) Measure.Set.univ :=
  blockDraw_safe (Safe.projectSecond (Safe.var _)) (Safe.projectFirst (Safe.var _))

theorem olderDraw_safe : Safe olderDraw Measure.Set.univ :=
  Safe.bind olderFirst_safe (Safe.ret olderOf_safe)

noncomputable def newestChain : Chain networkCell.toDrawFamily Rows Nodes where
  rootStat := Rows
  condStat := Rows
  root := networkCell.toDrawFamily
  cond := ⟨olderDraw, olderDraw_safe⟩
  kernel := newestDraw
  extend := newestRows
  kernelSafe := newestDraw_safe
  extendSafe := newestRows_safe

def turnCount (rows block : Law.Rows) : Nat := rows.length - block.length

def keepCount (rows block : Law.Rows) : Nat := rows.length - turnCount rows block

theorem newestOf_eval (nodes : Nodes.denote base) (block : Rows.denote base) :
    reals (newestOf.eval base newestOf_pure (nodes, block, ())) =
      (reals nodes).drop ((reals nodes).length - (denoteDecode base RowTy block).length) := by
  simp only [phrase_eval, Var.get]
  unfold reals
  simp only [dropAlongFn_eval, List.length_drop, List.map_drop, List.length_map]

theorem olderOf_eval (turned : Nodes.denote base) (given : (Ty.product Rows Nodes).denote base) :
    reals (olderOf.eval base olderOf_pure (turned, given, ())) =
      (reals turned).drop (reals given.2).length ++ reals given.2 := by
  simp only [phrase_eval, Var.get]
  unfold reals
  simp only [appendFn_eval, dropAlongFn_eval, List.map_append, List.map_drop, List.length_map]

private theorem frontWord_map_add_succ (offset : Nat) :
    ∀ count : Nat,
      (frontWord (count + 1)).map (· + offset) =
        (frontWord count).map (· + (offset + 1)) ++ [offset]
  | 0 => by simp [frontWord]
  | count + 1 => by
      change (count + 1 + offset) :: (frontWord (count + 1)).map (· + offset) =
        (count + (offset + 1)) :: ((frontWord count).map (· + (offset + 1)) ++ [offset])
      congr 1
      · omega
      · exact frontWord_map_add_succ offset count

private theorem innerTurn_eval {β L : Type} (read : L → List Row)
    (step : β → (Nat → L → L) → Nat → L → L)
    (stepped : ∀ spent inner position acc,
      read (step spent inner position acc) =
        Probability.Analysis.Gaussian.reverseRows position (read (inner (position + 1) acc))) :
    ∀ (old : List β) (offset : Nat) (current : L),
      read (old.foldr step (fun _ acc => acc) offset current) =
        ((frontWord old.length).map (· + offset)).foldl
          (fun acc place => Probability.Analysis.Gaussian.reverseRows place acc) (read current)
  | [], _, _ => rfl
  | spent :: old, offset, current => by
      rw [List.foldr_cons, stepped, innerTurn_eval read step stepped old (offset + 1) current,
        List.length_cons, frontWord_map_add_succ offset old.length, List.foldl_append,
        List.foldl_cons, List.foldl_nil]

private theorem outerTurn_walk {γ L : Type} (read : L → List Row)
    (step : γ → (Nat → L → L) → Nat → L → L)
    (oldCount : Nat)
    (stepped : ∀ moved rest offset current,
      ∃ next, step moved rest offset current = rest (offset + 1) next ∧
        read next =
          ((frontWord oldCount).map (· + offset)).foldl
            (fun acc place => Probability.Analysis.Gaussian.reverseRows place acc) (read current)) :
    ∀ (kept : List γ) (offset : Nat) (current : L),
      read (kept.foldr step (fun _ current => current) offset current) =
        ((blockWord oldCount kept.length).map (· + offset)).foldl
          (fun acc place => Probability.Analysis.Gaussian.reverseRows place acc) (read current)
  | [], _, _ => rfl
  | moved :: kept, offset, current => by
      obtain ⟨next, stepEq, readNext⟩ := stepped moved _ offset current
      rw [List.foldr_cons, stepEq,
        outerTurn_walk read step oldCount stepped kept (offset + 1) next,
        readNext, List.length_cons, blockWord, List.map_append, List.foldl_append, List.map_map]
      have shiftEq : ((· + offset) ∘ (· + 1)) = (· + (offset + 1)) := by
        funext x
        dsimp only [Function.comp]
        omega
      rw [shiftEq]

private theorem bubbleFrontFn_eval {c : Ctx} (env : Env base c) {α : Ty}
    (pure : Pure (bubbleFrontFn (c := c) (α := α)))
    (old : (Ty.list α).denote base) (offset : Nat) (current : Rows.denote base) :
    (denoteDecode base RowTy
          ((bubbleFrontFn (c := c) (α := α)).eval base pure env old offset current)).map toRow =
      ((frontWord (denoteDecode base α old).length).map (· + offset)).foldl
        (fun acc place => Probability.Analysis.Gaussian.reverseRows place acc)
        ((denoteDecode base RowTy current).map toRow) := by
  revert pure
  unfold bubbleFrontFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp (Pure.right (Pure.right pure))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, LiteralForm.denote]
  exact innerTurn_eval (fun curr => (denoteDecode base RowTy curr).map toRow) _
    (fun spent inner position acc =>
      RePPL.Distributions.GaussianVector.Moves.reverseAtFn_eval _ _ position _)
    (denoteDecode base α old) offset current

private theorem turnBlockFn_eval {c : Ctx} (env : Env base c) {α β : Ty}
    (pure : Pure (turnBlockFn (c := c) (α := α) (β := β)))
    (old : (Ty.list α).denote base) (kept : (Ty.list β).denote base) (rows : Rows.denote base) :
    (denoteDecode base RowTy
          ((turnBlockFn (c := c) (α := α) (β := β)).eval base pure env old kept rows)).map toRow =
      (blockWord (denoteDecode base α old).length (denoteDecode base β kept).length).foldl
        (fun acc place => Probability.Analysis.Gaussian.reverseRows place acc)
        ((denoteDecode base RowTy rows).map toRow) := by
  revert pure
  unfold turnBlockFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right (Pure.right pure))))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, LiteralForm.denote]
  refine (outerTurn_walk (fun curr => (denoteDecode base RowTy curr).map toRow) _
    (denoteDecode base α old).length
    (fun moved rest offset curr => ⟨_, rfl, bubbleFrontFn_eval _ _ old offset curr⟩)
    (denoteDecode base β kept) 0 rows).trans ?_
  simp only [Nat.add_zero, List.map_id']

theorem newestRows_eval (rows block : Rows.denote base) :
    ((denoteDecode base RowTy (newestRows.eval base newestRows_pure (rows, block, ())).1 ++
          denoteDecode base RowTy (newestRows.eval base newestRows_pure (rows, block, ())).2).map
        toRow =
      ((toNetwork (denoteDecode base RowTy rows)).reverseAlong
        (blockWord (turnCount (denoteDecode base RowTy rows) (denoteDecode base RowTy block))
          (keepCount (denoteDecode base RowTy rows) (denoteDecode base RowTy block)))).rows) ∧
      denoteDecode base RowTy (newestRows.eval base newestRows_pure (rows, block, ())).1 =
        (denoteDecode base RowTy (newestRows.eval base newestRows_pure (rows, block, ())).1 ++
          denoteDecode base RowTy (newestRows.eval base newestRows_pure (rows, block, ())).2).take
          (keepCount (denoteDecode base RowTy rows) (denoteDecode base RowTy block)) := by
  unfold newestRows keepCount turnCount
  simp only [phrase_eval, Var.get, Ty.share]
  rw [splitAlongFn_fst_eval, splitAlongFn_snd_eval, List.take_append_drop, splitAlongFn_fst_eval]
  have keepEq : ((denoteDecode base RowTy rows).take (denoteDecode base RowTy block).length).length =
      (denoteDecode base RowTy rows).length -
        ((denoteDecode base RowTy rows).length - (denoteDecode base RowTy block).length) := by
    rw [List.length_take]
    omega
  rw [keepEq]
  refine ⟨?_, rfl⟩
  rw [turnBlockFn_eval, splitAlongFn_snd_eval, splitAlongFn_fst_eval, canonFn_eval,
    List.length_drop, keepEq, RePPL.Distributions.GaussianVector.Moves.reverseAlong_rows]
  rfl

noncomputable def newestRoot (statistic parameter : (space Rows).Carrier) : Law.Rows :=
  rowsOf (newestChain.extendAt statistic parameter).1

noncomputable def newestBack (statistic parameter : (space Rows).Carrier) : Law.Rows :=
  rowsOf (newestChain.extendAt statistic parameter).2

theorem newest_rows (statistic parameter : (space Rows).Carrier) :
    ((newestRoot statistic parameter ++ newestBack statistic parameter).map toRow =
      ((toNetwork (rowsOf statistic)).reverseAlong
        (blockWord (turnCount (rowsOf statistic) (rowsOf parameter))
          (keepCount (rowsOf statistic) (rowsOf parameter)))).rows) ∧
      newestRoot statistic parameter =
        (newestRoot statistic parameter ++ newestBack statistic parameter).take
          (keepCount (rowsOf statistic) (rowsOf parameter)) := by
  have carried : Space.Comparison.toAtomic (Syntax.FirstOrder.product rowsCarrier rowsCarrier)
        (newestChain.extendAt statistic parameter) =
      newestRows.eval base newestRows_pure
        (Space.Comparison.toAtomic rowsCarrier statistic,
          Space.Comparison.toAtomic rowsCarrier parameter, ()) :=
    Safe.FirstOrder.toAtomic_meaning
      (Carrier.Space.FirstOrderContext.cons rowsCarrier
        (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
      (Syntax.FirstOrder.product rowsCarrier rowsCarrier) newestRows newestRows_pure
      newestRows_safe (statistic, parameter, ())
  have evaluated := newestRows_eval (Space.Comparison.toAtomic rowsCarrier statistic)
    (Space.Comparison.toAtomic rowsCarrier parameter)
  rw [← carried] at evaluated
  exact evaluated

theorem newestDraw_reading (parameter : (space Rows).Carrier) (entry : Nodes.denote base) :
    lawMeasure .sfin listCarrier
        (newestChain.kernelAt parameter (Space.Comparison.ofAtomic listCarrier entry)) =
      Measure.Measure.dirac listCarrier.space
        (realList ((reals entry).drop ((reals entry).length - (rowsOf parameter).length))) := by
  rw [Chain.kernelAt_apply]
  show lawMeasure .sfin listCarrier
    (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Phrase.ret newestOf)
      (Safe.ret newestOf_safe) (Space.Comparison.ofAtomic listCarrier entry, parameter, ()))) = _
  rw [Meaning.Fold.Laws.ret_everywhere, Meaning.Space.Laws.embed_unit]
  refine (lawMeasure_unit listCarrier _).trans (congrArg (Measure.Measure.dirac _) ?_)
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons listCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
    listCarrier newestOf newestOf_pure newestOf_safe
    (Space.Comparison.ofAtomic listCarrier entry, parameter, ())
  refine carried.trans ?_
  refine (realList_reals _).symm.trans (congrArg realList ?_)
  show reals (newestOf.eval base newestOf_pure
    (Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier entry),
      Space.Comparison.toAtomic rowsCarrier parameter, ())) = _
  rw [Space.Comparison.toAtomic_ofAtomic]
  exact newestOf_eval entry _

theorem newestRoot_reading (statistic parameter : (space Rows).Carrier) :
    lawMeasure .sfin listCarrier
        (newestChain.root.drawLaw (newestChain.extendAt statistic parameter).1) =
      (Law.relate (newestRoot statistic parameter)).map realList realList_measurable :=
  nodesDraw_reading _

theorem older_measurable (kept : List Measure.Real.Carrier) :
    Measure.MeasurableMap Law.Nodes listCarrier.space
      (fun turned => realList (turned.drop kept.length ++ kept)) :=
  Measure.MeasurableMap.comp realList_measurable
    (Measure.MeasurableMap.comp append_measurable
      (Measure.Space.pair_measurable (drop_measurable kept.length)
        (Measure.Kernel.vertical_map_measurable kept)))

theorem olderDraw_reading (statistic : (space Rows).Carrier) (entry : Nodes.denote base) :
    lawMeasure .sfin listCarrier
        (newestChain.condAt statistic (Space.Comparison.ofAtomic listCarrier entry)) =
      (Law.blockKernel (rowsOf statistic) (reals entry)).map
        (fun turned => realList (turned.drop (reals entry).length ++ reals entry))
        (older_measurable (reals entry)) := by
  show lawMeasure .sfin listCarrier
    (Marginal.law
      (Phrase.bind (blockDraw (c := [.product Rows Nodes]) (.projectSecond (.var .head))
        (.projectFirst (.var .head))) (Phrase.ret olderOf))
      (Safe.bind olderFirst_safe (Safe.ret olderOf_safe))
      ((statistic, Space.Comparison.ofAtomic listCarrier entry), ())) = _
  rw [Marginal.law_bind _ _ _ olderFirst_safe (Safe.ret olderOf_safe)]
  refine (lawMeasure_bind_reading listCarrier listCarrier _ _
    (Measure.Kernel.deterministic
      (fun turned : Nodes.denote base =>
        realList ((reals turned).drop (reals entry).length ++ reals entry))
      (Measure.MeasurableMap.comp (older_measurable (reals entry)) reals_measurable))
    fun turned => ?_).trans ?_
  · show _ = lawMeasure .sfin listCarrier
      (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Phrase.ret olderOf)
        (Safe.ret olderOf_safe)
        (Space.Comparison.ofAtomic listCarrier turned,
          (statistic, Space.Comparison.ofAtomic listCarrier entry), ())))
    rw [Meaning.Fold.Laws.ret_everywhere, Meaning.Space.Laws.embed_unit]
    refine Eq.trans (congrArg (Measure.Measure.dirac _) ?_) (lawMeasure_unit listCarrier _).symm
    have carried := Safe.FirstOrder.toAtomic_meaning
      (Carrier.Space.FirstOrderContext.cons listCarrier
        (Carrier.Space.FirstOrderContext.cons (context := [])
          (Syntax.FirstOrder.product rowsCarrier listCarrier) True.intro))
      listCarrier olderOf olderOf_pure olderOf_safe
      (Space.Comparison.ofAtomic listCarrier turned,
        (statistic, Space.Comparison.ofAtomic listCarrier entry), ())
    refine Eq.trans ?_ carried.symm
    refine Eq.trans (congrArg realList ?_) (realList_reals _)
    show _ = reals (olderOf.eval base olderOf_pure
      (Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier turned),
        (Space.Comparison.toAtomic rowsCarrier statistic,
          Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier entry)),
        ()))
    rw [Space.Comparison.toAtomic_ofAtomic, Space.Comparison.toAtomic_ofAtomic]
    exact (olderOf_eval turned (Space.Comparison.toAtomic rowsCarrier statistic, entry)).symm
  · rw [Measure.Measure.bind_deterministic]
    have first : lawMeasure .sfin listCarrier
          (Marginal.law (blockDraw (c := [.product Rows Nodes]) (.projectSecond (.var .head))
            (.projectFirst (.var .head))) olderFirst_safe
            ((statistic, Space.Comparison.ofAtomic listCarrier entry), ())) =
        (Law.blockKernel (rowsOf statistic) (reals entry)).map realList realList_measurable := by
      show lawMeasure .sfin listCarrier
        (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning _ olderFirst_safe
          ((statistic, Space.Comparison.ofAtomic listCarrier entry), ()))) = _
      rw [lawMeasure_embed]
      refine (blockDraw_law (c := [.product Rows Nodes])
        (Carrier.Space.FirstOrderContext.cons (context := [])
          (Syntax.FirstOrder.product rowsCarrier listCarrier) True.intro)
        (.projectSecond (.var .head)) (.projectFirst (.var .head))
        (Safe.projectSecond (Safe.var _)) (Safe.projectFirst (Safe.var _)) olderFirst_safe
        ((statistic, Space.Comparison.ofAtomic listCarrier entry), ())).trans ?_
      rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
      show (Probability.Analysis.Gaussian.restKernel
          (toRows (Meaning.FirstOrder.List.decode statistic))
          (readReals (Space.Comparison.ofAtomic listCarrier entry))).map
            realList realList_measurable = _
      unfold toRows rowsOf Law.blockKernel readReals
      rw [Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode, List.map_map,
        Space.Comparison.toAtomic_ofAtomic]
      rfl
    rw [first, Measure.Measure.map_comp]
    exact Measure.Measure.map_congr_function _ _ _
      (funext fun turned => by rw [reals_realList])

theorem olderBack_reading (statistic parameter : (space Rows).Carrier) (entry : Nodes.denote base) :
    lawMeasure .sfin listCarrier
        (newestChain.condAt (newestChain.extendAt statistic parameter).2
          (Space.Comparison.ofAtomic listCarrier entry)) =
      (Law.blockKernel (newestBack statistic parameter) (reals entry)).map
        (fun turned => realList (turned.drop (reals entry).length ++ reals entry))
        (older_measurable (reals entry)) :=
  olderDraw_reading _ entry

theorem length_whole (statistic parameter : (space Rows).Carrier) :
    (newestRoot statistic parameter ++ newestBack statistic parameter).length =
      (rowsOf statistic).length := by
  have lengths := congrArg List.length (newest_rows statistic parameter).1
  rw [List.length_map] at lengths
  rw [lengths]
  exact (Network.length_reverseAlong _ _).trans (length_toNetwork _)

theorem length_newestRoot (statistic parameter : (space Rows).Carrier) :
    (newestRoot statistic parameter).length = keepCount (rowsOf statistic) (rowsOf parameter) := by
  have kept := congrArg List.length (newest_rows statistic parameter).2
  rw [List.length_take, length_whole] at kept
  rw [kept]
  unfold keepCount turnCount
  omega

noncomputable def turnedPair (count : Nat) (turned : List Measure.Real.Carrier) :
    Nodes.denote base × Nodes.denote base :=
  (realList (turned.take count), realList (turned.drop count ++ turned.take count))

theorem turnedPair_measurable (count : Nat) :
    Measure.MeasurableMap Law.Nodes (Syntax.FirstOrder.product listCarrier listCarrier).space
      (turnedPair count) :=
  Measure.Space.pair_measurable
    (Measure.MeasurableMap.comp realList_measurable (take_measurable count))
    (Measure.MeasurableMap.comp realList_measurable
      (Measure.MeasurableMap.comp append_measurable
        (Measure.Space.pair_measurable (drop_measurable count) (take_measurable count))))

/-- Certifies exact forward-backward marginalization for advancing a Gaussian
belief network by one time step and pruning the previous step: drawing parent
then child states has the same joint distribution as drawing the pruned newest
belief rows and conditionally back-sampling the prior states.

Discharges `Chain.Flips` for `newestChain`. -/
theorem newestChain_flips : newestChain.Flips := fun statistic parameter => by
  refine flips_of_reading listCarrier listCarrier ?_
  refine (congrArg (fun measure : Measure.Measure listCarrier.space =>
    measure.bind (parentFirst listCarrier listCarrier (newestChain.kernelAt parameter)))
    (nodesDraw_reading statistic)).trans ?_
  refine Eq.trans ?_ (congrArg (fun measure : Measure.Measure listCarrier.space =>
    measure.bind (childFirst listCarrier listCarrier
      (newestChain.condAt (newestChain.extendAt statistic parameter).2)))
    (newestRoot_reading statistic parameter)).symm
  show ((Law.relate (rowsOf statistic)).map realList realList_measurable).bind _ =
    ((Law.relate (newestRoot statistic parameter)).map realList realList_measurable).bind _
  rw [Measure.Measure.bind_map, Measure.Measure.bind_map]
  have turned := relate_turned _ (rowsOf statistic) _ (newest_rows statistic parameter).1
  have sized := length_newestRoot statistic parameter
  have right : (Law.relate (newestRoot statistic parameter)).bind
        ((childFirst listCarrier listCarrier
          (newestChain.condAt (newestChain.extendAt statistic parameter).2)).precomp
            realList realList_measurable) =
      ((Law.relate (newestRoot statistic parameter)).bind
          (Law.blockKernel (newestBack statistic parameter))).map
        (turnedPair (keepCount (rowsOf statistic) (rowsOf parameter)))
        (turnedPair_measurable _) := by
    rw [Measure.Measure.map_bind]
    refine Measure.Measure.bind_congr_ae _
      ((Law.relate_length (newestRoot statistic parameter)).mono fun kept counted => ?_)
    show childFirst listCarrier listCarrier
        (newestChain.condAt (newestChain.extendAt statistic parameter).2) (realList kept) =
      (Law.blockKernel (newestBack statistic parameter) kept).map (turnedPair _)
        (turnedPair_measurable _)
    rw [childFirst_apply, olderBack_reading, reals_realList, Measure.Measure.map_comp]
    refine Measure.Measure.map_congr_on _
      (Law.blockKernel_starts (newestBack statistic parameter) kept) _
      (turnedPair_measurable _) fun grown starts => ?_
    obtain ⟨rest, rfl⟩ := starts
    have here : kept.length = keepCount (rowsOf statistic) (rowsOf parameter) :=
      counted.trans sized
    show (realList kept, realList ((kept ++ rest).drop kept.length ++ kept)) =
      turnedPair _ (kept ++ rest)
    unfold turnedPair
    rw [List.take_left' here, here]
  rw [right, Law.relate_entry, ← turned, Measure.Measure.map_comp]
  refine Eq.trans ?_ (Measure.Measure.bind_deterministic _ _ _)
  refine Measure.Measure.bind_congr_ae _
    ((Law.relate_length (rowsOf statistic)).mono fun front counted => ?_)
  show parentFirst listCarrier listCarrier (newestChain.kernelAt parameter) (realList front) =
    Measure.Measure.dirac _
      (turnedPair (keepCount (rowsOf statistic) (rowsOf parameter))
        (permute (blockWord (turnCount (rowsOf statistic) (rowsOf parameter))
          (keepCount (rowsOf statistic) (rowsOf parameter))) front))
  rw [parentFirst_apply, newestDraw_reading, Measure.Measure.map_dirac, reals_realList]
  refine congrArg (Measure.Measure.dirac _) ?_
  have frontCounted : (front.take (turnCount (rowsOf statistic) (rowsOf parameter))).length =
      turnCount (rowsOf statistic) (rowsOf parameter) := by
    rw [List.length_take, counted]
    unfold turnCount
    omega
  have backCounted : (front.drop (turnCount (rowsOf statistic) (rowsOf parameter))).length =
      keepCount (rowsOf statistic) (rowsOf parameter) := by
    rw [List.length_drop, counted]
    rfl
  have moved := permute_blockWord _ _ frontCounted backCounted
  rw [List.take_append_drop] at moved
  have dropped : front.length - (rowsOf parameter).length =
      turnCount (rowsOf statistic) (rowsOf parameter) := by
    rw [counted]
    rfl
  rw [dropped]
  unfold turnedPair
  rw [moved, List.take_left' backCounted, List.drop_left' backCounted, List.take_append_drop]

section DropFront

def rangeFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | count + 1 => start :: rangeFrom (start + 1) count

private theorem rangeFrom_succ_end (start : Nat) :
    ∀ count : Nat, rangeFrom start (count + 1) = rangeFrom start count ++ [start + count]
  | 0 => rfl
  | count + 1 => by
      show start :: rangeFrom (start + 1) (count + 1) =
        start :: rangeFrom (start + 1) count ++ [start + (count + 1)]
      rw [rangeFrom_succ_end (start + 1) count, List.cons_append]
      have h : start + 1 + count = start + (count + 1) := by omega
      rw [h]

private theorem rangeFrom_map_add (start offset : Nat) :
    ∀ count : Nat, (rangeFrom start count).map (· + offset) = rangeFrom (start + offset) count
  | 0 => rfl
  | count + 1 => by
      simp only [rangeFrom, List.map_cons, rangeFrom_map_add (start + 1) offset count]
      congr 2
      omega

theorem permute_rangeFrom_zero {α : Type} :
    ∀ (count : Nat) (first : α) (mid back : List α),
      mid.length = count →
        permute (rangeFrom 0 count) (first :: (mid ++ back)) = mid ++ first :: back
  | 0, _, [], _, _ => rfl
  | count + 1, first, second :: mid, back, sized => by
      have shifted := permute_map_add (rangeFrom 0 count) [second] (first :: (mid ++ back))
      simp only [List.length_singleton, List.singleton_append, rangeFrom_map_add, Nat.zero_add] at shifted
      change permute (rangeFrom 1 count) (swapAt 0 (first :: second :: (mid ++ back))) = _
      simp only [swapAt, List.cons_append]
      rw [shifted, permute_rangeFrom_zero count first mid back (by simpa using sized)]

private theorem permuteRow_rangeFrom_succ (count : Nat) (row : Row) :
    Row.swapColumns count (permuteRow (rangeFrom 0 count) row) =
      permuteRow (rangeFrom 0 (count + 1)) row := by
  unfold Row.swapColumns permuteRow permute
  rw [rangeFrom_succ_end 0 count, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]

noncomputable def sinkStep (elim row : Row) : Row × Row :=
  let index := elim.coefficients.length
  let slope := entry row.coefficients 0
  let rotated : Row := ⟨row.intercept, row.coefficients.tail ++ [slope], row.variance⟩
  (reverseFirst index elim rotated, reverseSecond index elim rotated)

noncomputable def sinkFirst : Row → List Row → List Row × Row
  | elim, [] => ([], elim)
  | elim, row :: rest =>
      let stepped := sinkStep elim row
      let after := sinkFirst stepped.2 rest
      (stepped.1 :: after.1, after.2)

theorem length_sinkFirst_fst : ∀ (elim : Row) (rest : List Row),
    (sinkFirst elim rest).1.length = rest.length
  | _, [] => rfl
  | elim, row :: rest => congrArg Nat.succ (length_sinkFirst_fst (sinkStep elim row).2 rest)

private theorem permuteRow_rangeFrom_head (j : Nat) (row : Row)
    (sized : row.coefficients.length = j + 1) :
    permuteRow (rangeFrom 0 j) row =
      ⟨row.intercept, row.coefficients.tail ++ [entry row.coefficients 0], row.variance⟩ := by
  cases coeffs : row.coefficients with
  | nil => rw [coeffs] at sized; cases sized
  | cons slope tail =>
      have tailLen : tail.length = j := by rw [coeffs] at sized; simpa using sized
      have rot := permute_rangeFrom_zero j slope tail [] tailLen
      rw [List.append_nil] at rot
      unfold permuteRow
      simp only [coeffs, rot, entry, List.getD_cons_zero, List.tail_cons]

private theorem reverseAlong_rangeFrom_eq_sinkFirst :
    ∀ (rest : List Row) (prefixRows : List Row) (elim : Row),
      elim.coefficients.length = prefixRows.length →
      TriangularFrom (prefixRows.length + 1) rest →
      (rangeFrom prefixRows.length rest.length).foldl (fun acc place => reverseRows place acc)
          (prefixRows ++ elim :: rest.map (permuteRow (rangeFrom 0 prefixRows.length))) =
        prefixRows ++ (sinkFirst elim rest).1 ++ [(sinkFirst elim rest).2]
  | [], prefixRows, elim, _, _ => by
      simp only [List.length_nil, rangeFrom, List.foldl_nil, List.map_nil, sinkFirst, List.append_nil]
  | row :: rest, prefixRows, elim, elimLen, tri => by
      have rowLen : row.coefficients.length = prefixRows.length + 1 := tri 0 row rfl
      have restTri : TriangularFrom (prefixRows.length + 2) rest := fun idx r found => by
        have h := tri (idx + 1) r found
        omega
      have rotEq : permuteRow (rangeFrom 0 prefixRows.length) row =
          ⟨row.intercept, row.coefficients.tail ++ [entry row.coefficients 0], row.variance⟩ :=
        permuteRow_rangeFrom_head prefixRows.length row rowLen
      let rotated : Row := ⟨row.intercept, row.coefficients.tail ++ [entry row.coefficients 0], row.variance⟩
      have rotLen : rotated.coefficients.length = prefixRows.length + 1 := by
        simp only [rotated, List.length_append, List.length_tail, List.length_singleton, rowLen]
        omega
      let first := reverseFirst prefixRows.length elim rotated
      let second := reverseSecond prefixRows.length elim rotated
      have firstLen : first.coefficients.length = prefixRows.length := by
        simp only [first, reverseFirst, Probability.Analysis.Gaussian.combine_length,
          List.length_take, elimLen, rotLen]
        omega
      have secondLen : second.coefficients.length = (prefixRows ++ [first]).length := by
        simp only [second, reverseSecond, Probability.Analysis.Gaussian.combine_length,
          List.length_append, List.length_singleton, elimLen]
        have hF : (reverseFirst prefixRows.length elim rotated).coefficients.length =
            prefixRows.length := firstLen
        rw [hF, Nat.min_self]
      have mapSwap : (rest.map (permuteRow (rangeFrom 0 prefixRows.length))).map
            (Row.swapColumns prefixRows.length) =
          rest.map (permuteRow (rangeFrom 0 (prefixRows ++ [first]).length)) := by
        rw [List.map_map, List.length_append, List.length_singleton]
        refine List.map_congr_left fun r _ => ?_
        exact permuteRow_rangeFrom_succ prefixRows.length r
      have step : reverseRows prefixRows.length
            (prefixRows ++ elim :: permuteRow (rangeFrom 0 prefixRows.length) row ::
              rest.map (permuteRow (rangeFrom 0 prefixRows.length))) =
          (prefixRows ++ [first]) ++ second ::
            rest.map (permuteRow (rangeFrom 0 (prefixRows ++ [first]).length)) := by
        rw [reverseRows_split elim _ _ rfl, rotEq, mapSwap]
        simp only [first, second, rotated, List.append_assoc, List.singleton_append]
      have ih := reverseAlong_rangeFrom_eq_sinkFirst rest (prefixRows ++ [first]) second secondLen
        (by rw [List.length_append, List.length_singleton]; exact restTri)
      rw [List.length_append, List.length_singleton] at ih
      simp only [List.length_cons, rangeFrom, List.foldl_cons, List.map_cons]
      rw [step]
      have step' : (prefixRows ++ [first]) ++ second ::
            rest.map (permuteRow (rangeFrom 0 (prefixRows ++ [first]).length)) =
          prefixRows ++ [first] ++ second ::
            rest.map (permuteRow (rangeFrom 0 (prefixRows.length + 1))) := by
        rw [List.length_append, List.length_singleton]
      rw [step', ih]
      simp only [sinkFirst, sinkStep, elimLen, first, second, rotated, List.append_assoc,
        List.singleton_append]

private theorem reverseAlong_zero_eq_sinkFirst (first : Row) (rest : List Row)
    (tri : Triangular (first :: rest)) :
    (rangeFrom 0 rest.length).foldl (fun acc place => reverseRows place acc) (first :: rest) =
      (sinkFirst first rest).1 ++ [(sinkFirst first rest).2] := by
  have firstLen : first.coefficients.length = ([] : List Row).length := tri 0 first rfl
  have restTri : TriangularFrom (([] : List Row).length + 1) rest := fun idx r found => by
    have h := tri (idx + 1) r found
    simp only [List.length_nil]
    omega
  have h := reverseAlong_rangeFrom_eq_sinkFirst rest [] first firstLen restTri
  have mapId : rest.map (permuteRow (rangeFrom 0 0)) = rest := List.map_id'' (fun _ => rfl) rest
  simpa [List.nil_append, mapId] using h

section FastDropCode

variable {c : Ctx}

ch def sinkFirstStepAt over c
    (combine : ℝ → List ℝ → List ℝ → List ℝ)
    (row : RowTy)
    (more : RowTy → List RowTy)
    (current : RowTy)
    (split : ℝ × List ℝ) (slope : ℝ) ⊢ RowTy :=
  (row.1 + slope * current.1,
    combine slope split.2 current.2.1,
    match toPositive? (toReal row.2.2 + slope * slope * toReal current.2.2) with
    | inl failed => 1
    | inr variance => variance)

ch def sinkSecondStepAt over c
    (combine : ℝ → List ℝ → List ℝ → List ℝ)
    (row : RowTy)
    (more : RowTy → List RowTy)
    (current : RowTy)
    (split : ℝ × List ℝ) (slope : ℝ)
    (first : RowTy) (gain : ℝ) ⊢ RowTy :=
  (current.1 - gain * first.1,
    snocFn (combine (-gain) current.2.1 first.2.1) gain,
    current.2.2 * row.2.2 / first.2.2)

ch def dropRestRowsFn over c ⊢ RowTy → List RowTy → List RowTy :=
  fun elim rest =>
    let combine := combineFn
    (foldr
      (fun row more current =>
        let split :=
          match listView row.2.1 with
          | inl _ => ((0 : ℝ), ([] : List ℝ))
          | inr cell => cell
        let slope := split.1
        let first := sinkFirstStepAt
        let gain := toReal current.2.2 * slope / first.2.2
        first :: more sinkSecondStepAt)
      (fun current => [])
      rest : RowTy → List RowTy) elim

ch def dropFirstRowFn over c ⊢ List RowTy → List RowTy :=
  fun rows =>
    match listView rows with
    | inl _ => []
    | inr headCell => dropRestRowsFn headCell.1 headCell.2

ch def dropFrontRowsFn over c ⊢ List ℝ → List RowTy → List RowTy :=
  fun budget rows =>
    (foldr
      (fun spent rest current => rest (dropFirstRowFn current))
      (fun current => current)
      budget : List RowTy → List RowTy) (canonFn rows)

theorem dropRestRowsFn_pure : Pure (dropRestRowsFn (c := c)) := by kernel_rfl

theorem dropFirstRowFn_pure : Pure (dropFirstRowFn (c := c)) := by kernel_rfl

theorem dropFrontRowsFn_pure : Pure (dropFrontRowsFn (c := c)) := by kernel_rfl

private theorem sinkFirstStepAt_eval (pure : Pure (sinkFirstStepAt (c := c)))
    (env : Env base
      (.real .all :: .product (.real .all) (.list (.real .all)) :: RowTy ::
        .arrow RowTy (.list RowTy) :: RowTy ::
        .arrow (.real .all) (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.list (.real .all)))) :: c))
    (combineEq : ∀ scalar left right,
      reals (env.2.2.2.2.2.1 scalar left right) = combine scalar.val (reals left) (reals right))
    (slopeEq : env.1.val = entry (reals env.2.2.2.2.1.2.1) 0)
    (tailEq : reals env.2.1.2 = (reals env.2.2.2.2.1.2.1).tail)
    (shaped : (reals env.2.2.2.2.1.2.1).length = (reals env.2.2.1.2.1).length + 1) :
    toRow ((sinkFirstStepAt (c := c)).eval base pure env) =
      (sinkStep (toRow env.2.2.1) (toRow env.2.2.2.2.1)).1 := by
  revert pure
  unfold sinkFirstStepAt
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
  have positive := pairVariance_positive env.2.2.1.2.2.property env.2.2.2.2.1.2.2.property
    (entry (reals env.2.2.2.2.1.2.1) 0)
  have tailLen : (reals env.2.2.2.2.1.2.1).tail.length = (reals env.2.2.1.2.1).length := by
    rw [List.length_tail, shaped]; omega
  split
  · rename_i refused
    rw [slopeEq] at refused
    cases (Carrier.Uniform.toPositive_of_positive positive).symm.trans refused
  · rename_i read equal
    rw [slopeEq] at equal
    have readValue : read = ⟨_, positive⟩ := Subtype.ext (Carrier.Base.classify_inr_val equal)
    subst readValue
    simp only [toRow, sinkStep, reverseFirst, pairSlope, pairVariance]
    rw [← tailLen, entry_concat_length, List.take_left' rfl, combineEq, tailEq, slopeEq]
    rfl

private theorem sinkSecondStepAt_eval (pure : Pure (sinkSecondStepAt (c := c)))
    (env : Env base
      (.real .all :: RowTy :: .real .all :: .product (.real .all) (.list (.real .all)) :: RowTy ::
        .arrow RowTy (.list RowTy) :: RowTy ::
        .arrow (.real .all) (.arrow (.list (.real .all)) (.arrow (.list (.real .all)) (.list (.real .all)))) :: c))
    (combineEq : ∀ scalar left right,
      reals (env.2.2.2.2.2.2.2.1 scalar left right) = combine scalar.val (reals left) (reals right))
    (slopeEq : env.2.2.1.val = entry (reals env.2.2.2.2.2.2.1.2.1) 0)
    (firstEq : toRow env.2.1 = (sinkStep (toRow env.2.2.2.2.1) (toRow env.2.2.2.2.2.2.1)).1)
    (gainEq : env.1.val =
      Probability.Real.Construction.Dedekind.div
        (Probability.Real.Construction.Dedekind.mul env.2.2.2.2.1.2.2.val env.2.2.1.val)
        env.2.1.2.2.val)
    (shaped : (reals env.2.2.2.2.2.2.1.2.1).length = (reals env.2.2.2.2.1.2.1).length + 1) :
    toRow ((sinkSecondStepAt (c := c)).eval base pure env) =
      (sinkStep (toRow env.2.2.2.2.1) (toRow env.2.2.2.2.2.2.1)).2 := by
  have tailLen : (reals env.2.2.2.2.2.2.1.2.1).tail.length = (reals env.2.2.2.2.1.2.1).length := by
    rw [List.length_tail, shaped]; omega
  have hFirstI : env.2.1.1.val = (sinkStep (toRow env.2.2.2.2.1) (toRow env.2.2.2.2.2.2.1)).1.intercept :=
    congrArg Row.intercept firstEq
  have hFirstC : reals env.2.1.2.1 = (sinkStep (toRow env.2.2.2.2.1) (toRow env.2.2.2.2.2.2.1)).1.coefficients :=
    congrArg Row.coefficients firstEq
  have hFirstV : env.2.1.2.2.val = (sinkStep (toRow env.2.2.2.2.1) (toRow env.2.2.2.2.2.2.1)).1.variance :=
    congrArg Row.variance firstEq
  have hSlopeAt : pairSlope (reals env.2.2.2.2.1.2.1).length
        ⟨env.2.2.2.2.2.2.1.1.val, (reals env.2.2.2.2.2.2.1.2.1).tail ++ [entry (reals env.2.2.2.2.2.2.1.2.1) 0],
          env.2.2.2.2.2.2.1.2.2.val⟩ =
      entry (reals env.2.2.2.2.2.2.1.2.1) 0 := by
    unfold pairSlope
    rw [← tailLen, entry_concat_length]
  have hGain : env.1.val =
      pairGain env.2.2.2.2.1.2.2.val env.2.2.2.2.2.2.1.2.2.val
        (pairSlope (reals env.2.2.2.2.1.2.1).length
          ⟨env.2.2.2.2.2.2.1.1.val, (reals env.2.2.2.2.2.2.1.2.1).tail ++ [entry (reals env.2.2.2.2.2.2.1.2.1) 0],
            env.2.2.2.2.2.2.1.2.2.val⟩) := by
    rw [gainEq, slopeEq, hFirstV]
    simp only [sinkStep, toRow, reverseFirst, pairGain]
    rw [hSlopeAt]
  revert pure
  unfold sinkSecondStepAt
  intro pure
  simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval, toRow, sinkStep, reverseSecond]
  congr 1
  · rw [hGain, hFirstI]
    rfl
  · rw [snocFn_reals, combineEq, hFirstC]
    change combine (Probability.Real.Construction.Dedekind.neg env.1.val) _ _ ++
      ([env.1.val] : List Measure.Real.Carrier) = _
    rw [hGain]
    rfl
  · change Probability.Real.Construction.Dedekind.div
      (Probability.Real.Construction.Dedekind.mul _ _) env.2.1.2.2.val = _
    rw [hFirstV]
    rfl

private theorem dropRestWalk
    (step : RowTy.denote base → (RowTy.denote base → Rows.denote base) → RowTy.denote base → Rows.denote base)
    (stepped : ∀ (row : RowTy.denote base) (more : RowTy.denote base → Rows.denote base) (current : RowTy.denote base),
      (reals row.2.1).length = (reals current.2.1).length + 1 →
      ∃ next : RowTy.denote base,
        toRow next = (sinkStep (toRow current) (toRow row)).2 ∧
        (denoteDecode base RowTy (step row more current)).map toRow =
          (sinkStep (toRow current) (toRow row)).1 :: (denoteDecode base RowTy (more next)).map toRow) :
    ∀ (rest : List (RowTy.denote base)) (current : RowTy.denote base),
      TriangularFrom ((reals current.2.1).length + 1) (rest.map toRow) →
      (denoteDecode base RowTy
            (rest.foldr step (fun _ => denoteEncode base RowTy []) current)).map toRow =
        (sinkFirst (toRow current) (rest.map toRow)).1
  | [], _, _ => by
      simp only [List.foldr_nil, denoteDecode_encode, List.map_nil, sinkFirst]
  | row :: rest, current, tri => by
      have rowLen : (reals row.2.1).length = (reals current.2.1).length + 1 := tri 0 (toRow row) rfl
      obtain ⟨next, nextEq, hStep⟩ := stepped row (rest.foldr step (fun _ => denoteEncode base RowTy []))
        current rowLen
      have nextLen : (reals next.2.1).length = (reals current.2.1).length + 1 := by
        have h := congrArg (fun r : Row => r.coefficients.length) nextEq
        change (reals next.2.1).length = _ at h
        rw [h]
        simp only [sinkStep, toRow, reverseSecond, reverseFirst,
          Probability.Analysis.Gaussian.combine_length, List.length_append,
          List.length_singleton, List.length_take, List.length_tail, rowLen]
        omega
      have restTri : TriangularFrom ((reals next.2.1).length + 1) (rest.map toRow) := fun idx r found => by
        have h := tri (idx + 1) r found
        omega
      rw [List.foldr_cons, hStep, dropRestWalk step stepped rest next restTri, nextEq]
      rfl

theorem dropRestRowsFn_eval (env : Env base c) (pure : Pure (dropRestRowsFn (c := c)))
    (elim : RowTy.denote base) (rest : Rows.denote base)
    (tri : TriangularFrom ((reals elim.2.1).length + 1) ((denoteDecode base RowTy rest).map toRow)) :
    (denoteDecode base RowTy
          ((dropRestRowsFn (c := c)).eval base pure env elim rest)).map toRow =
      (sinkFirst (toRow elim) ((denoteDecode base RowTy rest).map toRow)).1 := by
  revert pure
  unfold dropRestRowsFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure))))))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.eval_viewValue]
  exact dropRestWalk _ (fun row more current shaped => by
    let comb := (combineFn (c := .list RowTy :: RowTy :: c)).eval base rfl (rest, elim, env)
    have hCombine : ∀ scalar left right,
        reals (comb scalar left right) = combine scalar.val (reals left) (reals right) :=
      fun scalar left right => combineFn_reals _ rfl scalar left right
    let zeroLit : (Ty.real .all).denote base := ⟨base.rat 0, trivial⟩
    let spVal : (Ty.product (.real .all) (.list (.real .all))).denote base :=
      match denoteDecode base (.real .all) row.2.1 with
      | [] => (zeroLit, denoteEncode base (.real .all) [])
      | hd :: tl => (hd, denoteEncode base (.real .all) tl)
    have hSlope : spVal.1.val = entry (reals row.2.1) 0 := by
      cases hList : denoteDecode base (.real .all) row.2.1 with
      | nil =>
          simp only [spVal, zeroLit, hList, reals, List.map_nil, entry, List.getD_nil]
          exact RePPL.Distributions.Functions.List.rat_zero
      | cons hd tl =>
          simp only [spVal, hList, reals, List.map_cons, entry, List.getD_cons_zero]
    have hTail : reals spVal.2 = (reals row.2.1).tail := by
      cases hList : denoteDecode base (.real .all) row.2.1 with
      | nil => simp only [spVal, hList, reals, denoteDecode_encode, List.map_nil, List.tail_nil]
      | cons hd tl => simp only [spVal, hList, reals, denoteDecode_encode, List.map_cons, List.tail_cons]
    have hFirst := sinkFirstStepAt_eval (c := .list RowTy :: RowTy :: c) rfl
      (spVal.1, spVal, current, more, row, comb, rest, elim, env) hCombine hSlope hTail shaped
    let firstVal := (sinkFirstStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
      (spVal.1, spVal, current, more, row, comb, rest, elim, env)
    let gainVal := BinaryOp.eval base (.div rfl)
      (BinaryOp.eval base (.mul rfl) (UnaryOp.eval base (.widen (e := .all) (by decide)) current.2.2) spVal.1)
      firstVal.2.2
    let nextVal := (sinkSecondStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
      (gainVal, firstVal, spVal.1, spVal, current, more, row, comb, rest, elim, env)
    have hNext := sinkSecondStepAt_eval (c := .list RowTy :: RowTy :: c) rfl
      (gainVal, firstVal, spVal.1, spVal, current, more, row, comb, rest, elim, env)
      hCombine hSlope hFirst rfl shaped
    refine ⟨nextVal, hNext, ?_⟩
    simp only [LiteralForm.denote]
    cases hList : denoteDecode base (.real .all) row.2.1 with
    | nil =>
        have hFirst' : toRow ((sinkFirstStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
            (zeroLit, (zeroLit, denoteEncode base (.real .all) []),
              current, more, row, comb, rest, elim, env)) =
            (sinkStep (toRow current) (toRow row)).1 := by
          simpa [spVal, hList] using hFirst
        have hNext' : nextVal = (sinkSecondStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
            (BinaryOp.eval base (.div rfl)
                (BinaryOp.eval base (.mul rfl) (UnaryOp.eval base (.widen (e := .all) (by decide)) current.2.2) zeroLit)
                ((sinkFirstStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
                  (zeroLit, (zeroLit, denoteEncode base (.real .all) []),
                    current, more, row, comb, rest, elim, env)).2.2,
              (sinkFirstStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
                (zeroLit, (zeroLit, denoteEncode base (.real .all) []),
                  current, more, row, comb, rest, elim, env),
              zeroLit, (zeroLit, denoteEncode base (.real .all) []),
              current, more, row, comb, rest, elim, env) := by
          simp [nextVal, gainVal, firstVal, spVal, hList]
        simp only [denoteDecode_encode, List.map_cons]
        rw [hFirst', ← hNext']
    | cons hd tl =>
        have hFirst' : toRow ((sinkFirstStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
            (hd, (hd, denoteEncode base (.real .all) tl), current, more, row, comb, rest, elim, env)) =
            (sinkStep (toRow current) (toRow row)).1 := by
          simpa [spVal, hList] using hFirst
        have hNext' : nextVal = (sinkSecondStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
            (BinaryOp.eval base (.div rfl)
                (BinaryOp.eval base (.mul rfl) (UnaryOp.eval base (.widen (e := .all) (by decide)) current.2.2) hd)
                ((sinkFirstStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
                  (hd, (hd, denoteEncode base (.real .all) tl), current, more, row, comb, rest, elim, env)).2.2,
              (sinkFirstStepAt (c := .list RowTy :: RowTy :: c)).eval base rfl
                (hd, (hd, denoteEncode base (.real .all) tl), current, more, row, comb, rest, elim, env),
              hd, (hd, denoteEncode base (.real .all) tl), current, more, row, comb, rest, elim, env) := by
          simp [nextVal, gainVal, firstVal, spVal, hList]
        simp only [denoteDecode_encode, List.map_cons]
        rw [hFirst', ← hNext'])
    (denoteDecode base RowTy rest) elim tri

theorem dropFirstRowFn_eval (env : Env base c) (pure : Pure (dropFirstRowFn (c := c)))
    (rows : Rows.denote base) (tri : Triangular ((denoteDecode base RowTy rows).map toRow)) :
    (denoteDecode base RowTy ((dropFirstRowFn (c := c)).eval base pure env rows)).map toRow =
      match (denoteDecode base RowTy rows).map toRow with
      | [] => []
      | first :: rest => (sinkFirst first rest).1 := by
  revert pure
  unfold dropFirstRowFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, Surface.Derived.ListLaw.eval_nilValue,
    Surface.Derived.ListLaw.eval_viewValue]
  cases listed : denoteDecode base RowTy rows with
  | nil => simp only [denoteDecode_encode, List.map_nil]
  | cons first rest =>
      rw [listed, List.map_cons] at tri
      have firstLen : (reals first.2.1).length = 0 := tri 0 (toRow first) rfl
      have restTri : TriangularFrom ((reals first.2.1).length + 1) (rest.map toRow) := fun idx r found => by
        have h := tri (idx + 1) r found
        omega
      have evalRest := dropRestRowsFn_eval (c := .product RowTy (.list RowTy) :: .list RowTy :: c)
        ((first, denoteEncode base RowTy rest), rows, env) dropRestRowsFn_pure first
        (denoteEncode base RowTy rest) (by rwa [denoteDecode_encode])
      rw [denoteDecode_encode] at evalRest
      exact evalRest

theorem dropFirstRowFn_relate (env : Env base c) (pure : Pure (dropFirstRowFn (c := c)))
    (rows : Rows.denote base) (tri : Triangular ((denoteDecode base RowTy rows).map toRow))
    (nonempty : 1 ≤ (denoteDecode base RowTy rows).length) :
    (Law.relate (denoteDecode base RowTy rows)).map (List.drop 1) (drop_measurable 1) =
      Law.relate (denoteDecode base RowTy ((dropFirstRowFn (c := c)).eval base pure env rows)) ∧
    Triangular ((denoteDecode base RowTy ((dropFirstRowFn (c := c)).eval base pure env rows)).map toRow) ∧
    (denoteDecode base RowTy ((dropFirstRowFn (c := c)).eval base pure env rows)).length =
      (denoteDecode base RowTy rows).length - 1 := by
  cases listed : denoteDecode base RowTy rows with
  | nil => rw [listed] at nonempty; simp at nonempty
  | cons first rest =>
      have evalDrop := dropFirstRowFn_eval env pure rows tri
      rw [listed, List.map_cons] at evalDrop tri
      dsimp only at evalDrop
      let net : Network := toNetwork (first :: rest)
      have netRows : net.rows = toRow first :: rest.map toRow := by
        change canonFrom 0 (toRow first :: rest.map toRow) = _
        exact canonFrom_of_triangular _ 0 (fun idx r f => (tri idx r f).trans (Nat.zero_add idx).symm)
      let revNet : Network := net.reverseAlong (rangeFrom 0 rest.length)
      have revRows : revNet.rows = (sinkFirst (toRow first) (rest.map toRow)).1 ++
          [(sinkFirst (toRow first) (rest.map toRow)).2] := by
        unfold revNet
        rw [RePPL.Distributions.GaussianVector.Moves.reverseAlong_rows, netRows]
        have h := reverseAlong_zero_eq_sinkFirst (toRow first) (rest.map toRow) tri
        rwa [List.length_map] at h
      let takenNet : Network := revNet.take rest.length
      have takenRows : takenNet.rows = (sinkFirst (toRow first) (rest.map toRow)).1 := by
        change revNet.rows.take rest.length = _
        rw [revRows, List.take_left' ((length_sinkFirst_fst _ _).trans (List.length_map _))]
      have outRelate : Law.relate (denoteDecode base RowTy ((dropFirstRowFn (c := c)).eval base pure env rows)) =
          takenNet.law :=
        relate_of_rows _ takenNet (evalDrop.trans takenRows.symm)
      have outTri : Triangular ((denoteDecode base RowTy
          ((dropFirstRowFn (c := c)).eval base pure env rows)).map toRow) := by
        rw [evalDrop, ← takenRows]
        exact takenNet.triangular
      have outLen : (denoteDecode base RowTy ((dropFirstRowFn (c := c)).eval base pure env rows)).length =
          (first :: rest).length - 1 := by
        have h := congrArg List.length evalDrop
        rw [List.length_map, length_sinkFirst_fst, List.length_map] at h
        simpa using h
      refine ⟨?_, outTri, outLen⟩
      rw [outRelate]
      have takeLaw : (net.law.map (permute (rangeFrom 0 rest.length)) (permute_measurable _)).map
            (List.take rest.length) (take_measurable rest.length) = takenNet.law := by
        rw [Network.reverse_along]
        exact revNet.take_law rest.length
      rw [Measure.Measure.map_comp] at takeLaw
      have netLaw : Law.relate (first :: rest) = net.law := rfl
      rw [netLaw, ← takeLaw]
      refine Measure.Measure.map_congr_on _ net.law_length_null (drop_measurable 1)
        (Measure.MeasurableMap.comp (take_measurable rest.length) (permute_measurable _))
        fun xs sized => ?_
      have xsLen : xs.length = rest.length + 1 := by
        change xs.length = net.rows.length at sized
        rw [netRows, List.length_cons, List.length_map] at sized
        exact sized
      cases xs with
      | nil => simp at xsLen
      | cons x xt =>
          have xtLen : xt.length = rest.length := by simpa using xsLen
          have rot := permute_rangeFrom_zero rest.length x xt [] xtLen
          rw [List.append_nil] at rot
          show (x :: xt).drop 1 = (permute (rangeFrom 0 rest.length) (x :: xt)).take rest.length
          rw [rot, List.take_left' xtLen]
          rfl

theorem dropFrontRowsFn_relate (env : Env base c)
    (pure : Pure (dropFrontRowsFn (c := c)))
    (budget : (Ty.list (.real .all)).denote base) (rows : Rows.denote base)
    (enough : (denoteDecode base (.real .all) budget).length ≤ (denoteDecode base RowTy rows).length) :
    (Law.relate (denoteDecode base RowTy rows)).map
        (List.drop (denoteDecode base (.real .all) budget).length)
        (drop_measurable (denoteDecode base (.real .all) budget).length) =
      Law.relate (denoteDecode base RowTy
        ((dropFrontRowsFn (c := c)).eval base pure env budget rows)) ∧
    (denoteDecode base RowTy
        ((dropFrontRowsFn (c := c)).eval base pure env budget rows)).length =
      (denoteDecode base RowTy rows).length - (denoteDecode base (.real .all) budget).length := by
  revert pure
  unfold dropFrontRowsFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share]
  let startRows := (canonFn (c := .list RowTy :: .list (.real .all) :: c)).eval base rfl (rows, budget, env) rows
  have startCanon : (denoteDecode base RowTy startRows).map toRow =
      canonFrom 0 ((denoteDecode base RowTy rows).map toRow) :=
    canonFn_eval (c := .list RowTy :: .list (.real .all) :: c) rfl (rows, budget, env) rows
  have startTri : Triangular ((denoteDecode base RowTy startRows).map toRow) := by
    rw [startCanon]
    exact canon_triangular _
  have startLen : (denoteDecode base RowTy startRows).length = (denoteDecode base RowTy rows).length := by
    have h := congrArg List.length startCanon
    rw [List.length_map, length_canonFrom, List.length_map] at h
    exact h
  have startRelate : Law.relate (denoteDecode base RowTy rows) =
      Law.relate (denoteDecode base RowTy startRows) :=
    (relate_of_rows (denoteDecode base RowTy startRows) (toNetwork (denoteDecode base RowTy rows))
      startCanon).symm
  rw [startRelate]
  rw [← startLen] at enough ⊢
  have walk : ∀ (step : (Ty.real .all).denote base → (Rows.denote base → Rows.denote base) → Rows.denote base → Rows.denote base)
      (stepped : ∀ spent rest cur,
        Triangular ((denoteDecode base RowTy cur).map toRow) →
        1 ≤ (denoteDecode base RowTy cur).length →
        ∃ next : Rows.denote base,
          step spent rest cur = rest next ∧
          (Law.relate (denoteDecode base RowTy cur)).map (List.drop 1) (drop_measurable 1) =
            Law.relate (denoteDecode base RowTy next) ∧
          Triangular ((denoteDecode base RowTy next).map toRow) ∧
          (denoteDecode base RowTy next).length = (denoteDecode base RowTy cur).length - 1)
      (items : List ((Ty.real .all).denote base)) (cur : Rows.denote base),
      Triangular ((denoteDecode base RowTy cur).map toRow) →
      items.length ≤ (denoteDecode base RowTy cur).length →
      (Law.relate (denoteDecode base RowTy cur)).map (List.drop items.length) (drop_measurable items.length) =
        Law.relate (denoteDecode base RowTy (items.foldr step (fun x => x) cur)) ∧
      (denoteDecode base RowTy (items.foldr step (fun x => x) cur)).length =
        (denoteDecode base RowTy cur).length - items.length := by
    intro step stepped items
    induction items with
    | nil =>
        intro cur _ _
        refine ⟨?_, by simp⟩
        rw [List.foldr_nil, List.length_nil]
        exact (Measure.Measure.map_congr_function _ (drop_measurable 0) (Measure.MeasurableMap.identity _)
          (funext fun _ => rfl)).trans (Measure.Measure.map_id _)
    | cons spent items ih =>
        intro cur curTri curLong
        have oneLe : 1 ≤ (denoteDecode base RowTy cur).length := by simp at curLong; omega
        obtain ⟨next, stepEq, nextLaw, nextTri, nextLen⟩ := stepped spent _ cur curTri oneLe
        have nextLong : items.length ≤ (denoteDecode base RowTy next).length := by
          simp at curLong; omega
        obtain ⟨ihLaw, ihLen⟩ := ih next nextTri nextLong
        rw [List.foldr_cons, stepEq]
        refine ⟨?_, by rw [ihLen, nextLen]; simp; omega⟩
        rw [← ihLaw, ← nextLaw, Measure.Measure.map_comp]
        refine Measure.Measure.map_congr_function _ _ _ (funext fun xs => ?_)
        simp only [List.drop_drop, List.length_cons, Nat.add_comm]
  exact walk _ (fun spent rest cur curTri oneLe => by
    have stepRes := dropFirstRowFn_relate
      (c := .list RowTy :: .arrow (.list RowTy) (.list RowTy) :: .real .all :: .list RowTy :: .list (.real .all) :: c)
      (cur, rest, spent, rows, budget, env) dropFirstRowFn_pure cur curTri oneLe
    exact ⟨_, rfl, stepRes.1, stepRes.2.1, stepRes.2.2⟩)
    (denoteDecode base (.real .all) budget) startRows startTri enough

end FastDropCode

end DropFront

end RePPL.Inference.Marginal.Distributions.GaussianVector
