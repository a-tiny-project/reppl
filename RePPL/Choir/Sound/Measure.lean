import RePPL.Choir.Sound.Relation
import Trust.Claim

/-! The values a finite measure carries, as the soundness proof reads them.

Support, the relations `Agreeing`, `Reaching` and `Linked` that the code cases
carry between a dialect measure and the graph's, and products over a shape
with their definedness.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open Problib.Probability

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-! ### The values a table carries

`Table.scale` and `Table.bind` are list operations, and each step of the list
is an equation between them that `rfl` proves. These lemmas are all the
induction the code cases need. -/

/-- Scaling moves no value. -/
theorem mem_scale {α : Type} (factor : Finite.NNTerm) (property : α → Prop)
    (weights : List (α × Finite.NNTerm)) (each : ∀ row ∈ weights, property row.1) :
    ∀ row ∈ (Finite.Table.scale factor ⟨weights⟩).weights, property row.1 := by
  intro row member
  obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
  exact each original inside

/-- Every value a bind carries came out of a kernel it ran. -/
theorem mem_bind {α β : Type} (kernel : α → Finite.Table β) (property : β → Prop) :
    (weights : List (α × Finite.NNTerm)) →
    (∀ row ∈ weights, ∀ inner ∈ (kernel row.1).weights, property inner.1) →
    ∀ row ∈ (Finite.Table.bind ⟨weights⟩ kernel).weights, property row.1
  | [], _, row, member => by
      rw [show (Finite.Table.bind (⟨[]⟩ : Finite.Table α) kernel).weights = [] from rfl]
        at member
      simp at member
  | (value, weight) :: rest, each, row, member => by
      rw [Finite.Table.Same.bind_cons, List.mem_append] at member
      rcases member with head | tail
      · exact mem_scale weight property (kernel value).weights
          (fun inner inside => each (value, weight) (List.mem_cons_self ..) inner inside) row head
      · exact mem_bind kernel property rest
          (fun other inner => each other (List.mem_cons_of_mem _ inner)) row tail

theorem mem_scale_of_mem {α : Type} (factor : Finite.NNTerm) (weights : List (α × Finite.NNTerm))
    (row : α × Finite.NNTerm) (member : row ∈ weights) :
    (row.1, Finite.NNTerm.mul factor row.2) ∈
      (Finite.Table.scale factor (⟨weights⟩ : Finite.Table α)).weights :=
  List.mem_map_of_mem (f := fun entry => (entry.1, Finite.NNTerm.mul factor entry.2)) member

/-- Every value a kernel produces at a row of a table is a value the bind
carries, at some weight. -/
theorem mem_bind_of_mem {α β : Type} (kernel : α → Finite.Table β) :
    (weights : List (α × Finite.NNTerm)) → ∀ row ∈ weights, ∀ inner ∈ (kernel row.1).weights,
      ∃ weight, (inner.1, weight)
        ∈ (Finite.Table.bind (⟨weights⟩ : Finite.Table α) kernel).weights
  | [], _, member, _, _ => by simp at member
  | head :: rest, row, member, inner, inside => by
      rw [Finite.Table.Same.bind_cons]
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨Finite.NNTerm.mul row.2 inner.2,
          List.mem_append_left _ (mem_scale_of_mem row.2 (kernel row.1).weights inner inside)⟩
      · obtain ⟨weight, found⟩ := mem_bind_of_mem kernel rest row tail inner inside
        exact ⟨weight, List.mem_append_right _ found⟩

/-! ### Agreement as a relation

`RelatedMeasure` compares two measures over `Value ty` and `ty.denote`. `vmap`
needs the same comparison one level up, over *tables* indexed by a shape, and it
builds those tables with the same `Shape.product` fold on both sides. So the
comparison is stated once with the relation as a parameter, and proved closed
under `dirac` and `bind`, which is all a product is. -/

/-- Two measures on two carriers agree under a relation when no pair of
integrands that cannot tell related values apart can tell them apart.

The integrands have to agree only at values the right-hand measure actually
carries, exactly as in `RelatedStores` and for the same reason: a `bind` learns
its continuation's measure only at the rows its source produced, so agreement
anywhere else is not something a caller can supply. -/
def Agreeing {α β : Type} (relation : α → β → Prop)
    (left : Finite.Table α) (right : Finite.Table β) : Prop :=
  ∀ (atLeft : α → Finite.NNTerm) (atRight : β → Finite.NNTerm),
    (∀ (value : α) (semantic : β), Supported right semantic → relation value semantic →
      (atLeft value).denote = (atRight semantic).denote) →
    (left.integral atLeft).denote = (right.integral atRight).denote

/-- The module's statement asks for agreement at every related pair, which is a
stronger hypothesis than agreement at the carried ones, so it follows. -/
theorem relatedMeasure_of_agreeing {ty : Ty} {answers : Finite.Table (Value ty)}
    {mu : Finite.Table (ty.denote Finite.base)}
    (agreeing : Agreeing (Related ty) answers mu) : RelatedMeasure ty answers mu :=
  fun atStored atSemantic agreement =>
    agreeing atStored atSemantic fun value semantic _ pair => agreement value semantic pair

/-- A value a kernel carries at a row of a measure is a value the bind carries. -/
theorem supported_bind {β delta : Type} {right : Finite.Table β}
    {other : β → Finite.Table delta} {semantic : β} {answer : delta}
    (outer : Supported right semantic) (inner : Supported (other semantic) answer) :
    Supported (right.bind other) answer := by
  obtain ⟨carried, place, name⟩ := outer
  obtain ⟨inside, place', name'⟩ := inner
  cases right with
  | mk rows =>
      obtain ⟨weight, found⟩ :=
        mem_bind_of_mem other rows carried place inside (by rw [name]; exact place')
      exact ⟨(answer, weight), by rw [name'] at found; exact found, rfl⟩

/-- Point masses at related values agree. -/
theorem agreeing_dirac {α β : Type} (relation : α → β → Prop)
    (value : α) (semantic : β) (pair : relation value semantic) :
    Agreeing relation (Finite.Table.dirac value) (Finite.Table.dirac semantic) := by
  intro atLeft atRight agreement
  rw [Finite.Table.integral_dirac, Finite.Table.integral_dirac]
  exact agreement value semantic ⟨(semantic, Finite.NNTerm.one), List.mem_cons_self .., rfl⟩ pair

/-- Agreement is closed under `bind`: agreeing sources and continuations that
agree at every related pair the source carries give agreeing binds. -/
theorem agreeing_bind {α β γ delta : Type} {source : α → β → Prop}
    {target : γ → delta → Prop} {left : Finite.Table α} {right : Finite.Table β}
    (agreeing : Agreeing source left right)
    {kernel : α → Finite.Table γ} {other : β → Finite.Table delta}
    (step : ∀ (value : α) (semantic : β), Supported right semantic → source value semantic →
      Agreeing target (kernel value) (other semantic)) :
    Agreeing target (left.bind kernel) (right.bind other) := by
  intro atLeft atRight agreement
  rw [Finite.Table.integral_bind, Finite.Table.integral_bind]
  refine agreeing _ _ fun value semantic supported pair => ?_
  refine step value semantic supported pair _ _ fun answer inner carried answerPair => ?_
  exact agreement answer inner (supported_bind supported carried) answerPair

/-! ### What a product reaches

`Agreeing` says nothing about rows, and `Reaches` is stated row by row, so the
product needs the second half too: every table the dialect's product carries is
related, index by index, to a table the graph's product carries. -/

/-- Every row of one measure is related to a value the other carries. -/
def Reaching {α β : Type} (relation : α → β → Prop)
    (left : Finite.Table α) (right : Finite.Table β) : Prop :=
  ∀ row ∈ left.weights, ∃ semantic, relation row.1 semantic ∧ Supported right semantic

theorem reaching_dirac {α β : Type} (relation : α → β → Prop)
    (value : α) (semantic : β) (pair : relation value semantic) :
    Reaching relation (Finite.Table.dirac value) (Finite.Table.dirac semantic) := by
  intro row member
  rw [show (Finite.Table.dirac value).weights = [(value, Finite.NNTerm.one)] from rfl,
    List.mem_singleton] at member
  exact ⟨semantic, by rw [member]; exact pair,
    ⟨(semantic, Finite.NNTerm.one), List.mem_cons_self .., rfl⟩⟩

theorem reaching_bind {α β gamma delta : Type} {source : α → β → Prop}
    {target : gamma → delta → Prop} {left : Finite.Table α} {right : Finite.Table β}
    (reaching : Reaching source left right)
    {kernel : α → Finite.Table gamma} {other : β → Finite.Table delta}
    (step : ∀ (value : α) (semantic : β), source value semantic →
      Reaching target (kernel value) (other semantic)) :
    Reaching target (left.bind kernel) (right.bind other) := by
  cases left with
  | mk weights =>
      refine mem_bind kernel
        (fun reached : gamma => ∃ semantic, target reached semantic ∧
          Supported (right.bind other) semantic)
        weights (fun row member inner inside => ?_)
      obtain ⟨semantic, pair, carried, place, name⟩ := reaching row member
      obtain ⟨answer, answerPair, inside', place', name'⟩ := step row.1 semantic pair inner inside
      cases right with
      | mk rows =>
          obtain ⟨weight, found⟩ :=
            mem_bind_of_mem other rows carried place inside'
              (by rw [name]; exact place')
          exact ⟨answer, answerPair, ⟨(answer, weight), by rw [name'] at found; exact found, rfl⟩⟩

/-! ### Products over a shape, with their definedness

`vmap` builds the same `Shape.product` on both sides, in the partial-table
effect: the graph's family is one table per index, the dialect's is one region
run per index. The families do not depend on one another, so the product is a
fold of independent binds --- but a `bindTable?` whose source has no rows never
asks its continuation, so an index whose table is empty makes every later index
irrelevant, and the graph's product can be defined while a later index's is not.
`Reaching` is what makes that safe: it transports emptiness from the graph to
the dialect, so wherever the graph short circuits the dialect short circuits at
the same index. -/

/-- Agreement and reach together: what one index of a `vmap` delivers, and what
its product must deliver. -/
def Linked {α β : Type} (relation : α → β → Prop)
    (left : Finite.Table α) (right : Finite.Table β) : Prop :=
  Agreeing relation left right ∧ Reaching relation left right

/-- Agreement and reach see only a table's values and the reals its weights
denote, so a table that is `Same` as a linked one is linked too. -/
@[trust_claim] theorem linked_of_same {α β : Type} {relation : α → β → Prop} {left other : Finite.Table α}
    {right : Finite.Table β} (same : Finite.Table.Same left other)
    (linked : Linked relation other right) : Linked relation left right := by
  obtain ⟨agreeing, reaching⟩ := linked
  refine ⟨fun atLeft atRight agreement => ?_, fun row member => ?_⟩
  · rw [same.integral]
    exact agreeing atLeft atRight agreement
  · obtain ⟨twin, inside, name⟩ := same.mem member
    obtain ⟨semantic, pair, supported⟩ := reaching twin inside
    exact ⟨semantic, by rw [← name]; exact pair, supported⟩

/-- Reach transports emptiness backwards: a measure that reaches an empty one
carries no rows of its own. This is what makes a product's short circuit safe.
A `bindTable?` whose source has no rows succeeds without ever asking its
continuation, so an undefined later index cannot make the graph's product
undefined --- and cannot make the dialect's undefined either, because the
dialect's measure at that index is empty too. -/
theorem weights_nil_of_reaching {α β : Type} {relation : α → β → Prop}
    {left : Finite.Table α} {right : Finite.Table β}
    (reaching : Reaching relation left right) (empty : right.weights = []) :
    left.weights = [] := by
  cases rows : left.weights with
  | nil => rfl
  | cons row rest =>
      obtain ⟨_, _, carried, place, _⟩ := reaching row (by rw [rows]; exact List.mem_cons_self ..)
      rw [empty] at place
      exact (List.not_mem_nil place).elim

/-- Two empty measures are linked. -/
theorem linked_nil {α β : Type} (relation : α → β → Prop)
    (left : Finite.Table α) (right : Finite.Table β)
    (emptyLeft : left.weights = []) (emptyRight : right.weights = []) :
    Linked relation left right := by
  refine ⟨fun atLeft atRight _ => ?_, fun row member => ?_⟩
  · rw [show left = (⟨[]⟩ : Finite.Table α) by
        cases left; exact congrArg Finite.Table.mk emptyLeft,
      show right = (⟨[]⟩ : Finite.Table β) by
        cases right; exact congrArg Finite.Table.mk emptyRight,
      Finite.Table.integral_nil, Finite.Table.integral_nil]
  · rw [emptyLeft] at member
    exact (List.not_mem_nil member).elim

/-- The table effect's product at one extent, as a bind of measures. -/
theorem finProduct_succ {β : Type} (extent : Nat)
    (family : Fin (extent + 1) → Option (Finite.Table β)) :
    Shape.finProduct Finite.tableReturn Finite.tableBind (extent + 1) family
      = (family 0).bind fun head =>
          Finite.bindTable? head fun value =>
            (Shape.finProduct Finite.tableReturn Finite.tableBind extent
                fun coordinate => family coordinate.succ).bind fun tail =>
              Finite.bindTable? tail fun rest =>
                some (Finite.Table.dirac (Fin.cases (motive := fun _ => β) value rest)) := rfl

/-- A bind whose continuation is nowhere defined only succeeds on no rows. -/
theorem weights_nil_of_bindTable? {α β : Type} {source : Finite.Table α}
    {continuation : α → Option (Finite.Table β)} {result : Finite.Table β}
    (ran : Finite.bindTable? source continuation = some result)
    (nowhere : ∀ value, continuation value = none) : source.weights = [] := by
  cases rows : source.weights with
  | nil => rfl
  | cons row rest =>
      have shape : source = ⟨row :: rest⟩ := by
        cases source; exact congrArg Finite.Table.mk rows
      rw [shape, Finite.bindTable?_cons, nowhere row.1] at ran
      simp at ran

/-- An extent-indexed product in the table effect: defined on the graph's side,
defined on the dialect's, and linked. -/
theorem finProduct_linked {α β : Type} (relation : α → β → Prop) :
    (extent : Nat) → (dialect : Fin extent → Option (Finite.Table α)) →
    (graph : Fin extent → Option (Finite.Table β)) →
    (∀ (coordinate : Fin extent) (mu : Finite.Table β), graph coordinate = some mu →
      ∃ nu, dialect coordinate = some nu ∧ Linked relation nu mu) →
    ∀ (bigGraph : Finite.Table (Fin extent → β)),
      Shape.finProduct Finite.tableReturn Finite.tableBind extent graph = some bigGraph →
      ∃ bigDialect, Shape.finProduct Finite.tableReturn Finite.tableBind extent dialect
          = some bigDialect ∧
        Linked (fun (table : Fin extent → α) (other : Fin extent → β) =>
          ∀ coordinate, relation (table coordinate) (other coordinate)) bigDialect bigGraph
  | 0, _, _, _, bigGraph, ran => by
      obtain rfl : Finite.Table.dirac (fun (coordinate : Fin 0) => coordinate.elim0)
          = bigGraph := Option.some.inj ran
      exact ⟨Finite.Table.dirac (fun coordinate => coordinate.elim0), rfl,
        agreeing_dirac _ _ _ fun coordinate => coordinate.elim0,
        reaching_dirac _ _ _ fun coordinate => coordinate.elim0⟩
  | extent + 1, dialect, graph, each, bigGraph, ran => by
      rw [finProduct_succ] at ran
      cases headGraph : graph 0 with
      | none => rw [headGraph] at ran; simp at ran
      | some headMu =>
          rw [headGraph, Option.bind_some] at ran
          obtain ⟨headNu, headDialect, headLinked⟩ := each 0 headMu headGraph
          rw [finProduct_succ, headDialect, Option.bind_some]
          cases tailGraph : Shape.finProduct Finite.tableReturn Finite.tableBind extent
              (fun coordinate => graph coordinate.succ) with
          | none =>
              have nowhere : ∀ value : β,
                  ((Shape.finProduct Finite.tableReturn Finite.tableBind extent
                      fun coordinate => graph coordinate.succ).bind fun tail =>
                    Finite.bindTable? tail fun rest =>
                      some (Finite.Table.dirac
                        (Fin.cases (motive := fun _ => β) value rest))) = none :=
                fun value => by rw [tailGraph]; rfl
              have emptyGraph : headMu.weights = [] := weights_nil_of_bindTable? ran nowhere
              have shape : headMu = ⟨[]⟩ := by
                cases headMu; exact congrArg Finite.Table.mk emptyGraph
              rw [shape, Finite.bindTable?_nil] at ran
              obtain rfl := Option.some.inj ran
              have emptyDialect : headNu = ⟨[]⟩ := by
                cases headNu
                exact congrArg Finite.Table.mk
                  (weights_nil_of_reaching headLinked.2 emptyGraph)
              rw [emptyDialect, Finite.bindTable?_nil]
              exact ⟨⟨[]⟩, rfl, linked_nil _ _ _ rfl rfl⟩
          | some tailMuG =>
              obtain ⟨tailNu, tailDialect, tailLinked⟩ :=
                finProduct_linked relation extent
                  (fun coordinate => dialect coordinate.succ)
                  (fun coordinate => graph coordinate.succ)
                  (fun coordinate mu found => each coordinate.succ mu found)
                  tailMuG tailGraph
              rw [tailGraph] at ran
              simp only [Option.bind_some, Finite.bindTable?_total] at ran
              obtain rfl := Option.some.inj ran
              rw [tailDialect]
              simp only [Option.bind_some, Finite.bindTable?_total]
              refine ⟨_, rfl, ?_, ?_⟩
              · refine agreeing_bind headLinked.1 fun value semantic _ pair => ?_
                refine agreeing_bind tailLinked.1 fun tail otherTail _ tailPair => ?_
                refine agreeing_dirac _ _ _ fun coordinate => ?_
                refine Fin.cases ?_ ?_ coordinate
                · exact pair
                · exact fun inner => tailPair inner
              · refine reaching_bind headLinked.2 fun value semantic pair => ?_
                refine reaching_bind tailLinked.2 fun tail otherTail tailPair => ?_
                refine reaching_dirac _ _ _ fun coordinate => ?_
                refine Fin.cases ?_ ?_ coordinate
                · exact pair
                · exact fun inner => tailPair inner

theorem product_nil {β : Type} (family : Shape.Index ([] : Shape) → Option (Finite.Table β)) :
    Shape.product Finite.tableReturn Finite.tableBind [] family
      = (family ()).bind fun measure =>
          Finite.bindTable? measure fun value =>
            some (Finite.Table.dirac fun (_ : Shape.Index ([] : Shape)) => value) := rfl

theorem product_cons {β : Type} (extent : Nat) (rest : Shape)
    (family : Shape.Index (extent :: rest) → Option (Finite.Table β)) :
    Shape.product Finite.tableReturn Finite.tableBind (extent :: rest) family
      = (Shape.finProduct Finite.tableReturn Finite.tableBind extent fun coordinate =>
          Shape.product Finite.tableReturn Finite.tableBind rest fun index =>
            family (coordinate, index)).bind fun table =>
          Finite.bindTable? table fun value =>
            some (Finite.Table.dirac fun (index : Shape.Index (extent :: rest)) =>
              value index.1 index.2) := rfl

/-- A shape-indexed product in the table effect: defined on the graph's side,
defined on the dialect's, and linked index by index. -/
theorem product_linked {α β : Type} (relation : α → β → Prop) :
    (shape : Shape) → (dialect : Shape.Index shape → Option (Finite.Table α)) →
    (graph : Shape.Index shape → Option (Finite.Table β)) →
    (∀ (index : Shape.Index shape) (mu : Finite.Table β), graph index = some mu →
      ∃ nu, dialect index = some nu ∧ Linked relation nu mu) →
    ∀ (bigGraph : Finite.Table (Shape.Index shape → β)),
      Shape.product Finite.tableReturn Finite.tableBind shape graph = some bigGraph →
      ∃ bigDialect, Shape.product Finite.tableReturn Finite.tableBind shape dialect
          = some bigDialect ∧
        Linked (fun (table : Shape.Index shape → α) (other : Shape.Index shape → β) =>
          ∀ index, relation (table index) (other index)) bigDialect bigGraph
  | [], dialect, graph, each, bigGraph, ran => by
      rw [product_nil] at ran
      cases only : graph () with
      | none => rw [only] at ran; simp at ran
      | some mu =>
          obtain ⟨nu, place, linked⟩ := each () mu only
          rw [only, Option.bind_some, Finite.bindTable?_total] at ran
          obtain rfl := Option.some.inj ran
          rw [product_nil, place, Option.bind_some, Finite.bindTable?_total]
          refine ⟨_, rfl, ?_, ?_⟩
          · refine agreeing_bind linked.1 fun value semantic _ pair => ?_
            exact agreeing_dirac _ _ _ fun _ => pair
          · refine reaching_bind linked.2 fun value semantic pair => ?_
            exact reaching_dirac _ _ _ fun _ => pair
  | extent :: rest, dialect, graph, each, bigGraph, ran => by
      rw [product_cons] at ran
      cases inner : Shape.finProduct Finite.tableReturn Finite.tableBind extent
          (fun coordinate => Shape.product Finite.tableReturn Finite.tableBind rest
            fun index => graph (coordinate, index)) with
      | none => rw [inner] at ran; simp at ran
      | some bigTable =>
          obtain ⟨dialectTable, place, tableLinked⟩ :=
            finProduct_linked _ extent
              (fun coordinate => Shape.product Finite.tableReturn Finite.tableBind rest
                fun index => dialect (coordinate, index))
              (fun coordinate => Shape.product Finite.tableReturn Finite.tableBind rest
                fun index => graph (coordinate, index))
              (fun coordinate mu found =>
                product_linked relation rest (fun index => dialect (coordinate, index))
                  (fun index => graph (coordinate, index))
                  (fun index inner found => each (coordinate, index) inner found) mu found)
              bigTable inner
          rw [inner, Option.bind_some, Finite.bindTable?_total] at ran
          obtain rfl := Option.some.inj ran
          rw [product_cons, place, Option.bind_some, Finite.bindTable?_total]
          refine ⟨_, rfl, ?_, ?_⟩
          · refine agreeing_bind tableLinked.1 fun table other _ pair => ?_
            exact agreeing_dirac _ _ _ fun index => pair index.1 index.2
          · refine reaching_bind tableLinked.2 fun table other pair => ?_
            exact reaching_dirac _ _ _ fun index => pair index.1 index.2

end RePPL.Choir
