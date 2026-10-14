import RePPL.Ch.Finite.Rename
import Trust.Claim

/-! # Read sites of a memo table

A continuation that uses its table only by reading it at keys from the
enclosing context depends on the table only through those reads. `sites`
replaces each such read by a fresh variable, one per syntactic read site, and
records the read's key. Substituting each read back for its variable gives the
continuation again (`sites_subst`), so the continuation's meaning at a table is
the abstracted continuation's meaning at the values read.

The site variables sit between the continuation's own binders and the
enclosing context, in `Sites count result outer`. A site is numbered in the
order the walk meets it, and a repeated key keeps one site per read.
-/

set_option autoImplicit false

namespace RePPL.Ag.Memo

open RePPL.Ch

/-! ### The context of read sites -/

/-- `count` site variables of the table's result type above the enclosing
context. -/
@[reducible] def Sites : Nat → Ty → Ctx → Ctx
  | 0, _, outer => outer
  | count + 1, result, outer => result :: Sites count result outer

/-- The site variable at a position, if the position is below the count. -/
def siteVar {result : Ty} {outer : Ctx} :
    (count : Nat) → Nat → Option (Var (Sites count result outer) result)
  | 0, _ => none
  | _ + 1, 0 => some .head
  | count + 1, position + 1 => Var.tail <$> siteVar count position

/-- An enclosing variable beneath the site variables. -/
def outerVar {result : Ty} {outer : Ctx} {ty : Ty} :
    (count : Nat) → Var outer ty → Var (Sites count result outer) ty
  | 0, boundVar => boundVar
  | count + 1, boundVar => .tail (outerVar count boundVar)

/-- Send each site variable to an image and each enclosing variable along
`rest`. -/
def sitesSubst {result : Ty} {outer target : Ctx} :
    (count : Nat) → (Fin count → Val target result) → Substitution outer target →
      Substitution (Sites count result outer) target
  | 0, _, rest, _, boundVar => rest boundVar
  | _ + 1, images, _, _, .head => images 0
  | count + 1, images, rest, _, .tail boundVar =>
      sitesSubst count (fun position => images position.succ) rest boundVar

theorem sitesSubst_site {result : Ty} {outer target : Ctx} :
    (count : Nat) → (images : Fin count → Val target result) → (rest : Substitution outer target) →
      (position : Nat) → (site : Var (Sites count result outer) result) →
      siteVar count position = some site →
      ∃ bounded : position < count, sitesSubst count images rest site = images ⟨position, bounded⟩
  | 0, _, _, _, _, found => by cases found
  | _ + 1, _, _, 0, site, found => by
      cases found
      exact ⟨Nat.zero_lt_succ _, rfl⟩
  | count + 1, images, rest, position + 1, site, found => by
      change Var.tail <$> siteVar count position = some site at found
      revert found
      cases inner : siteVar (result := result) (outer := outer) count position with
      | none => intro found; cases found
      | some below =>
          intro found
          cases found
          obtain ⟨bounded, equal⟩ :=
            sitesSubst_site count (fun position => images position.succ) rest position below inner
          exact ⟨Nat.succ_lt_succ bounded, equal⟩

theorem sitesSubst_outer {result : Ty} {outer target : Ctx} {ty : Ty} :
    (count : Nat) → (images : Fin count → Val target result) → (rest : Substitution outer target) →
      (boundVar : Var outer ty) → sitesSubst count images rest (outerVar count boundVar) = rest boundVar
  | 0, _, _, _ => rfl
  | count + 1, images, rest, boundVar =>
      sitesSubst_outer count (fun position => images position.succ) rest boundVar

/-! ### Abstracting the reads -/

/-- How a variable that holds the table reads it: the key a read records, and
the variable that stands for the read at each site number. -/
structure Reader (outer target : Ctx) (key argument result : Ty) where
  record : Val outer argument → Val outer key
  site : Nat → Option (Var target result)

/-- The variable beneath the newest binder, if it is not the binder. -/
def untail? : {bound : Ty} → {source : Ctx} → {ty : Ty} → Var (bound :: source) ty →
    Option (Var source ty)
  | _, _, _, .head => none
  | _, _, _, .tail boundVar => some boundVar

/-- The table variables of a context, each with its reader. -/
abbrev Readers (source target outer : Ctx) (key : Ty) :=
  {argument result : Ty} → Var source (.arrow argument result) →
    Option (Reader outer target key argument result)

/-- A binder holds no table. The tables beneath it move up one. -/
def Readers.lift {source target outer : Ctx} {key bound : Ty}
    (readers : Readers source target outer key) :
    Readers (bound :: source) (bound :: target) outer key := fun boundVar =>
  (untail? boundVar).bind fun inner => (readers inner).map fun reader =>
    ⟨reader.record, fun position => Var.tail <$> reader.site position⟩

/-- A binder inside the continuation is not enclosing, so a key that mentions
it records nothing. -/
def skipBinder {source outer : Ctx} {bound : Ty} (keys : Finite.PartialRenaming source outer) :
    Finite.PartialRenaming (bound :: source) outer
  | _, .head => none
  | _, .tail boundVar => keys boundVar

/-- The variable a value is, if it is one. -/
def varOf? {context : Ctx} {ty : Ty} : Val context ty → Option (Var context ty)
  | .var boundVar => some boundVar
  | _ => none

theorem varOf?_some {context : Ctx} {ty : Ty} {value : Val context ty} {boundVar : Var context ty}
    (found : varOf? value = some boundVar) : value = .var boundVar := by
  cases value <;> first | cases found; rfl | cases found

/-- What a walk returns: the abstracted phrase and the keys of its sites, in
order. -/
abbrev Found (target outer : Ctx) (key : Ty) (judgment : Judgment) :=
  Option (Phrase target judgment × List (Val outer key))

/-- One read site: a table variable applied to a key from the enclosing
context, at a site number the reader has. -/
def readSite {source target outer : Ctx} {key argument result : Ty}
    (function : Val source (.arrow argument result)) (argument : Val source argument)
    (readers : Readers source target outer key) (keys : Finite.PartialRenaming source outer)
    (position : Nat) : Found target outer key (.val result) :=
  (varOf? function).bind fun table =>
    (readers table).bind fun reader =>
      (Finite.renameOption argument keys).bind fun recorded =>
        (reader.site position).map fun site => (.var site, [reader.record recorded])

/-- Combine one child. -/
def found₁ {target outer : Ctx} {key : Ty} {first judgment : Judgment} {childTarget : Ctx}
    (combine : Phrase childTarget first → Phrase target judgment)
    (child : Found childTarget outer key first) : Found target outer key judgment :=
  child.map fun found => (combine found.1, found.2)

/-- Combine two children, numbering the second's sites after the first's. -/
def found₂ {target outer : Ctx} {key : Ty} {first second judgment : Judgment}
    {firstTarget secondTarget : Ctx}
    (combine : Phrase firstTarget first → Phrase secondTarget second → Phrase target judgment)
    (left : Found firstTarget outer key first) (right : Nat → Found secondTarget outer key second)
    (position : Nat) : Found target outer key judgment :=
  left.bind fun leftFound =>
    (right (position + leftFound.2.length)).map fun rightFound =>
      (combine leftFound.1 rightFound.1, leftFound.2 ++ rightFound.2)

/-- Combine three children, numbering each one's sites after those before it. -/
def found₃ {target outer : Ctx} {key : Ty} {first second third judgment : Judgment}
    {firstTarget secondTarget thirdTarget : Ctx}
    (combine : Phrase firstTarget first → Phrase secondTarget second →
      Phrase thirdTarget third → Phrase target judgment)
    (one : Found firstTarget outer key first) (two : Nat → Found secondTarget outer key second)
    (three : Nat → Found thirdTarget outer key third) (position : Nat) :
    Found target outer key judgment :=
  one.bind fun oneFound =>
    (two (position + oneFound.2.length)).bind fun twoFound =>
      (three (position + oneFound.2.length + twoFound.2.length)).map fun threeFound =>
        (combine oneFound.1 twoFound.1 threeFound.1,
          oneFound.2 ++ twoFound.2 ++ threeFound.2)

/-- Abstract every read site of a phrase. `reading` renames the variables that
are not tables, `readers` recognizes the tables, `keys` strengthens a key to
the enclosing context, and `position` is the number of the next site. -/
def sites {outer : Ctx} {key : Ty} : {source : Ctx} → {judgment : Judgment} →
    Phrase source judgment → {target : Ctx} → Finite.PartialRenaming source target →
    Readers source target outer key → Finite.PartialRenaming source outer → Nat →
    Found target outer key judgment
  | _, _, .var boundVar, _, reading, _, _, _ =>
      (reading boundVar).map fun image => (.var image, [])
  | _, _, .unit, _, _, _, _, _ => some (.unit, [])
  | _, _, .bool value, _, _, _, _, _ => some (.bool value, [])
  | _, _, .atom value, _, _, _, _, _ => some (.atom value, [])
  | _, _, .atomEq left right, _, reading, readers, keys, position =>
      found₂ Phrase.atomEq (sites left reading readers keys position)
        (sites right reading readers keys) position
  | _, _, .indexEq left right, _, reading, readers, keys, position =>
      found₂ Phrase.indexEq (sites left reading readers keys position)
        (sites right reading readers keys) position
  | _, _, .indexArith op left right, _, reading, readers, keys, position =>
      found₂ (Phrase.indexArith op) (sites left reading readers keys position)
        (sites right reading readers keys) position
  | _, _, .nat value, _, _, _, _, _ => some (.nat value, [])
  | _, _, .real value, _, _, _, _, _ => some (.real value, [])
  | _, _, .nnrat value, _, _, _, _, _ => some (.nnrat value, [])
  | _, _, .positive value, _, _, _, _, _ => some (.positive value, [])
  | _, _, .interval value, _, _, _, _, _ => some (.interval value, [])
  | _, _, .literal form value, _, _, _, _, _ => some (.literal form value, [])
  | _, _, .nullary op, _, _, _, _, _ => some (.nullary op, [])
  | _, _, .pair left right, _, reading, readers, keys, position =>
      found₂ Phrase.pair (sites left reading readers keys position)
        (sites right reading readers keys) position
  | _, _, .projectFirst child, _, reading, readers, keys, position =>
      found₁ Phrase.projectFirst (sites child reading readers keys position)
  | _, _, .projectSecond child, _, reading, readers, keys, position =>
      found₁ Phrase.projectSecond (sites child reading readers keys position)
  | _, _, .inl child, _, reading, readers, keys, position =>
      found₁ Phrase.inl (sites child reading readers keys position)
  | _, _, .inr child, _, reading, readers, keys, position =>
      found₁ Phrase.inr (sites child reading readers keys position)
  | _, _, .valueSumCases scrutinee left right, _, reading, readers, keys, position =>
      found₃ Phrase.valueSumCases (sites scrutinee reading readers keys position)
        (sites left reading.lift readers.lift (skipBinder keys))
        (sites right reading.lift readers.lift (skipBinder keys)) position
  | _, _, .lam body, _, reading, readers, keys, position =>
      found₁ Phrase.lam (sites body reading.lift readers.lift (skipBinder keys) position)
  | _, _, .app function argument, _, reading, readers, keys, position =>
      match readSite function argument readers keys position with
      | some found => some found
      | none =>
          found₂ Phrase.app (sites function reading readers keys position)
            (sites argument reading readers keys) position
  | _, _, .ite condition left right, _, reading, readers, keys, position =>
      found₃ Phrase.ite (sites condition reading readers keys position)
        (sites left reading readers keys) (sites right reading readers keys) position
  | _, _, .binary op left right, _, reading, readers, keys, position =>
      found₂ (Phrase.binary op) (sites left reading readers keys position)
        (sites right reading readers keys) position
  | _, _, .unary op child, _, reading, readers, keys, position =>
      found₁ (Phrase.unary op) (sites child reading readers keys position)
  | _, _, .reduce op numeric child, _, reading, readers, keys, position =>
      found₁ (Phrase.reduce op numeric) (sites child reading readers keys position)
  | _, _, .tabulate body, _, reading, readers, keys, position =>
      found₁ Phrase.tabulate (sites body reading.lift readers.lift (skipBinder keys) position)
  | _, _, .tensorIndex tensor index, _, reading, readers, keys, position =>
      found₂ Phrase.tensorIndex (sites tensor reading readers keys position)
        (sites index reading readers keys) position
  | _, _, .listNil, _, _, _, _, _ => some (.listNil, [])
  | _, _, .listCons head tail, _, reading, readers, keys, position =>
      found₂ Phrase.listCons (sites head reading readers keys position)
        (sites tail reading readers keys) position
  | _, _, .listView child, _, reading, readers, keys, position =>
      found₁ Phrase.listView (sites child reading readers keys position)
  | _, _, .listFold step initial values, _, reading, readers, keys, position =>
      found₃ Phrase.listFold (sites step reading readers keys position)
        (sites initial reading readers keys) (sites values reading readers keys) position
  | _, _, .argsNil, _, _, _, _, _ => some (.argsNil, [])
  | _, _, .argsCons first rest, _, reading, readers, keys, position =>
      found₂ Phrase.argsCons (sites first reading readers keys position)
        (sites rest reading readers keys) position
  | _, _, .ret value, _, reading, readers, keys, position =>
      found₁ Phrase.ret (sites value reading readers keys position)
  | _, _, .realFn function argument, _, reading, readers, keys, position =>
      found₁ (Phrase.realFn function) (sites argument reading readers keys position)
  | _, _, .prim primitive arguments, _, reading, readers, keys, position =>
      found₁ (Phrase.prim primitive) (sites arguments reading readers keys position)
  | _, _, .lift body, _, reading, readers, keys, position =>
      found₁ Phrase.lift (sites body reading readers keys position)
  | _, _, .bind source body, _, reading, readers, keys, position =>
      found₂ Phrase.bind (sites source reading readers keys position)
        (sites body reading.lift readers.lift (skipBinder keys)) position
  | _, _, .score weight, _, reading, readers, keys, position =>
      found₁ Phrase.score (sites weight reading readers keys position)
  | _, _, .normalize body, _, reading, readers, keys, position =>
      found₁ Phrase.normalize (sites body reading readers keys position)
  | _, _, .sumCases scrutinee left right, _, reading, readers, keys, position =>
      found₃ Phrase.sumCases (sites scrutinee reading readers keys position)
        (sites left reading.lift readers.lift (skipBinder keys))
        (sites right reading.lift readers.lift (skipBinder keys)) position
  | _, _, .superpose countable body, _, reading, readers, keys, position =>
      found₁ (Phrase.superpose countable)
        (sites body reading.lift readers.lift (skipBinder keys) position)
  | _, _, .mem keyType body, _, reading, readers, keys, position =>
      found₁ (Phrase.mem keyType) (sites body reading.lift readers.lift (skipBinder keys) position)
  | _, _, .vmap values body, _, reading, readers, keys, position =>
      found₂ Phrase.vmap (sites values reading readers keys position)
        (sites body reading.lift readers.lift (skipBinder keys)) position
  | _, _, .thunk body, _, reading, readers, keys, position =>
      found₁ Phrase.thunk (sites body reading readers keys position)
  | _, _, .force value, _, reading, readers, keys, position =>
      found₁ Phrase.force (sites value reading readers keys position)
  | _, _, .recur body, _, reading, readers, keys, position =>
      found₁ Phrase.recur (sites body reading.lift readers.lift (skipBinder keys) position)
termination_by structural _ _ phrase => phrase

/-! ### Substituting the reads back -/

/-- The keys a walk found are the entries of `final` from `position` on. -/
def Listed {outer : Ctx} {key : Ty} (final : List (Val outer key)) (position : Nat)
    (found : List (Val outer key)) : Prop :=
  ∀ offset, offset < found.length → final[position + offset]? = found[offset]?

theorem Listed.left {outer : Ctx} {key : Ty} {final : List (Val outer key)} {position : Nat}
    {first second : List (Val outer key)} (listed : Listed final position (first ++ second)) :
    Listed final position first := fun offset bounded => by
  rw [listed offset (by rw [List.length_append]; omega), List.getElem?_append_left bounded]

theorem Listed.right {outer : Ctx} {key : Ty} {final : List (Val outer key)} {position : Nat}
    {first second : List (Val outer key)} (listed : Listed final position (first ++ second)) :
    Listed final (position + first.length) second := fun offset bounded => by
  have equal := listed (first.length + offset) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at equal
  rw [Nat.add_assoc]
  exact equal

theorem Listed.third {outer : Ctx} {key : Ty} {final : List (Val outer key)} {position : Nat}
    {first second third : List (Val outer key)}
    (listed : Listed final position (first ++ second ++ third)) :
    Listed final (position + first.length + second.length) third := by
  have rest := listed.right
  rwa [List.length_append, ← Nat.add_assoc] at rest

/-- What the back substitution must do: undo the renaming, undo the key
strengthening, and send each site's variable to its read. -/
structure Undoes {source target outer : Ctx} {key : Ty}
    (reading : Finite.PartialRenaming source target) (readers : Readers source target outer key)
    (keys : Finite.PartialRenaming source outer) (back : Substitution target source)
    (keyBack : Renaming outer source) (final : List (Val outer key)) : Prop where
  rename : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
    reading boundVar = some image → back image = .var boundVar
  strengthen : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var outer ty),
    keys boundVar = some image → keyBack image = boundVar
  read : ∀ {argument result : Ty} (table : Var source (.arrow argument result))
    (reader : Reader outer target key argument result), readers table = some reader →
    ∀ (position : Nat) (site : Var target result) (recorded : Val outer argument),
      reader.site position = some site → final[position]? = some (reader.record recorded) →
      back site = .app (.var table) (recorded.rename keyBack)

theorem Undoes.lift {source target outer : Ctx} {key bound : Ty}
    {reading : Finite.PartialRenaming source target} {readers : Readers source target outer key}
    {keys : Finite.PartialRenaming source outer} {back : Substitution target source}
    {keyBack : Renaming outer source} {final : List (Val outer key)}
    (undoes : Undoes reading readers keys back keyBack final) :
    Undoes (Finite.PartialRenaming.lift (bound := bound) reading) (Readers.lift (bound := bound) readers)
      (skipBinder (bound := bound) keys) (Substitution.lift (bound := bound) back)
      (Renaming.skip bound keyBack) final where
  rename := by
    intro ty boundVar image found
    cases boundVar with
    | head => cases found; rfl
    | tail boundVar =>
        change Var.tail <$> reading boundVar = some image at found
        revert found
        cases inner : reading boundVar with
        | none => intro found; cases found
        | some below =>
            intro found
            cases found
            change (back below).weaken bound = _
            rw [undoes.rename boundVar below inner]
            rfl
  strengthen := by
    intro ty boundVar image found
    cases boundVar with
    | head => cases found
    | tail boundVar => exact congrArg Var.tail (undoes.strengthen boundVar image found)
  read := by
    intro argument result table reader found position site recorded siteFound listed
    cases table with
    | head => cases found
    | tail table =>
        change (readers table).map _ = some reader at found
        revert found
        cases inner : readers table with
        | none => intro found; cases found
        | some below =>
            intro found
            cases found
            change Var.tail <$> below.site position = some site at siteFound
            revert siteFound
            cases belowSite : below.site position with
            | none => intro siteFound; cases siteFound
            | some belowVar =>
                intro siteFound
                cases siteFound
                change (back belowVar).weaken bound = _
                rw [undoes.read table below inner position belowVar recorded belowSite listed]
                simp only [Phrase.weaken, Phrase.rename, Phrase.rename_comp]
                rfl

theorem found₁_some {target outer : Ctx} {key : Ty} {first judgment : Judgment} {childTarget : Ctx}
    {combine : Phrase childTarget first → Phrase target judgment}
    {child : Found childTarget outer key first} {result : Phrase target judgment}
    {found : List (Val outer key)} (defined : found₁ combine child = some (result, found)) :
    ∃ inner, child = some (inner, found) ∧ result = combine inner := by
  unfold found₁ at defined
  revert defined
  cases child with
  | none => intro defined; cases defined
  | some pair => intro defined; cases defined; exact ⟨pair.1, rfl, rfl⟩

theorem found₂_some {target outer : Ctx} {key : Ty} {first second judgment : Judgment}
    {firstTarget secondTarget : Ctx}
    {combine : Phrase firstTarget first → Phrase secondTarget second → Phrase target judgment}
    {left : Found firstTarget outer key first} {right : Nat → Found secondTarget outer key second}
    {position : Nat} {result : Phrase target judgment} {found : List (Val outer key)}
    (defined : found₂ combine left right position = some (result, found)) :
    ∃ leftResult leftFound rightResult rightFound,
      left = some (leftResult, leftFound) ∧
        right (position + leftFound.length) = some (rightResult, rightFound) ∧
        result = combine leftResult rightResult ∧ found = leftFound ++ rightFound := by
  unfold found₂ at defined
  revert defined
  cases left with
  | none => intro defined; cases defined
  | some leftPair =>
      intro defined
      simp only [Option.bind_some] at defined
      revert defined
      cases rightFound : right (position + leftPair.2.length) with
      | none => intro defined; cases defined
      | some rightPair =>
          intro defined
          cases defined
          exact ⟨leftPair.1, leftPair.2, rightPair.1, rightPair.2, rfl, rightFound, rfl, rfl⟩

theorem found₃_some {target outer : Ctx} {key : Ty} {first second third judgment : Judgment}
    {firstTarget secondTarget thirdTarget : Ctx}
    {combine : Phrase firstTarget first → Phrase secondTarget second →
      Phrase thirdTarget third → Phrase target judgment}
    {one : Found firstTarget outer key first} {two : Nat → Found secondTarget outer key second}
    {three : Nat → Found thirdTarget outer key third} {position : Nat}
    {result : Phrase target judgment} {found : List (Val outer key)}
    (defined : found₃ combine one two three position = some (result, found)) :
    ∃ oneResult oneFound twoResult twoFound threeResult threeFound,
      one = some (oneResult, oneFound) ∧
        two (position + oneFound.length) = some (twoResult, twoFound) ∧
        three (position + oneFound.length + twoFound.length) = some (threeResult, threeFound) ∧
        result = combine oneResult twoResult threeResult ∧
        found = oneFound ++ twoFound ++ threeFound := by
  unfold found₃ at defined
  revert defined
  cases one with
  | none => intro defined; cases defined
  | some onePair =>
      intro defined
      simp only [Option.bind_some] at defined
      revert defined
      cases twoFound : two (position + onePair.2.length) with
      | none => intro defined; cases defined
      | some twoPair =>
          intro defined
          simp only [Option.bind_some] at defined
          revert defined
          cases threeFound : three (position + onePair.2.length + twoPair.2.length) with
          | none => intro defined; cases defined
          | some threePair =>
              intro defined
              cases defined
              exact ⟨onePair.1, onePair.2, twoPair.1, twoPair.2, threePair.1, threePair.2,
                rfl, twoFound, threeFound, rfl, rfl⟩

/-- Substituting each site's read back for its variable gives the phrase the
walk started from. -/
@[trust_claim] theorem sites_subst {outer : Ctx} {key : Ty} {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} (reading : Finite.PartialRenaming source target)
      (readers : Readers source target outer key) (keys : Finite.PartialRenaming source outer)
      (position : Nat) {result : Phrase target judgment} {found : List (Val outer key)},
      sites phrase reading readers keys position = some (result, found) →
      ∀ (back : Substitution target source) (keyBack : Renaming outer source)
        (final : List (Val outer key)),
        Undoes reading readers keys back keyBack final → Listed final position found →
        result.subst back = phrase := by
  induction phrase with
  | var boundVar =>
      intro _ reading _ _ _ result found defined back keyBack final undoes _
      change (reading boundVar).map _ = some (result, found) at defined
      revert defined
      cases inner : reading boundVar with
      | none => intro defined; cases defined
      | some image =>
          intro defined
          cases defined
          exact undoes.rename boundVar image inner
  | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ | literal _ _
    | nullary _ | listNil | argsNil =>
      intro _ _ _ _ _ _ _ defined _ _ _ _ _
      cases defined
      rfl
  | projectFirst child childIH | projectSecond child childIH | inl child childIH
  | inr child childIH | listView child childIH | ret child childIH | lift child childIH
  | score child childIH | normalize child childIH | thunk child childIH | force child childIH
  | prim _ child childIH | realFn _ child childIH | reduce _ _ child childIH
  | unary _ child childIH =>
      intro _ reading readers keys position result found defined back keyBack final undoes listed
      obtain ⟨inner, childFound, rfl⟩ := found₁_some defined
      simp only [Phrase.subst, childIH reading readers keys position childFound back keyBack final
        undoes listed]
  | lam child childIH | tabulate child childIH | superpose _ child childIH | mem _ child childIH
  | recur child childIH =>
      intro _ reading readers keys position result found defined back keyBack final undoes listed
      obtain ⟨inner, childFound, rfl⟩ := found₁_some defined
      simp only [Phrase.subst, childIH reading.lift readers.lift (skipBinder keys) position
        childFound back.lift _ final undoes.lift listed]
  | atomEq left right leftIH rightIH | pair left right leftIH rightIH
  | indexEq left right leftIH rightIH | indexArith _ left right leftIH rightIH
  | binary _ left right leftIH rightIH | tensorIndex left right leftIH rightIH
  | listCons left right leftIH rightIH | argsCons left right leftIH rightIH =>
      intro _ reading readers keys position result found defined back keyBack final undoes listed
      obtain ⟨leftResult, leftFound, rightResult, rightFound, leftDefined, rightDefined, rfl, rfl⟩ :=
        found₂_some defined
      simp only [Phrase.subst,
        leftIH reading readers keys position leftDefined back keyBack final undoes listed.left,
        rightIH reading readers keys _ rightDefined back keyBack final undoes listed.right]
  | bind left right leftIH rightIH | vmap left right leftIH rightIH =>
      intro _ reading readers keys position result found defined back keyBack final undoes listed
      obtain ⟨leftResult, leftFound, rightResult, rightFound, leftDefined, rightDefined, rfl, rfl⟩ :=
        found₂_some defined
      simp only [Phrase.subst,
        leftIH reading readers keys position leftDefined back keyBack final undoes listed.left,
        rightIH reading.lift readers.lift (skipBinder keys) _ rightDefined back.lift _ final
          undoes.lift listed.right]
  | ite first second third firstIH secondIH thirdIH
  | listFold first second third firstIH secondIH thirdIH =>
      intro _ reading readers keys position result found defined back keyBack final undoes listed
      obtain ⟨oneResult, oneFound, twoResult, twoFound, threeResult, threeFound, oneDefined,
        twoDefined, threeDefined, rfl, rfl⟩ := found₃_some defined
      simp only [Phrase.subst,
        firstIH reading readers keys position oneDefined back keyBack final undoes
          listed.left.left,
        secondIH reading readers keys _ twoDefined back keyBack final undoes listed.left.right,
        thirdIH reading readers keys _ threeDefined back keyBack final undoes listed.third]
  | valueSumCases first second third firstIH secondIH thirdIH
  | sumCases first second third firstIH secondIH thirdIH =>
      intro _ reading readers keys position result found defined back keyBack final undoes listed
      obtain ⟨oneResult, oneFound, twoResult, twoFound, threeResult, threeFound, oneDefined,
        twoDefined, threeDefined, rfl, rfl⟩ := found₃_some defined
      simp only [Phrase.subst,
        firstIH reading readers keys position oneDefined back keyBack final undoes
          listed.left.left,
        secondIH reading.lift readers.lift (skipBinder keys) _ twoDefined back.lift _ final
          undoes.lift listed.left.right,
        thirdIH reading.lift readers.lift (skipBinder keys) _ threeDefined back.lift _ final
          undoes.lift listed.third]
  | app function argument functionIH argumentIH =>
      intro _ reading readers keys position result found defined back keyBack final undoes listed
      simp only [sites] at defined
      revert defined
      cases site : readSite function argument readers keys position with
      | some pair =>
          intro defined
          cases defined
          unfold readSite at site
          revert site
          cases table? : varOf? function with
          | none => intro site; cases site
          | some table =>
              cases reader? : readers table with
              | none => intro site; simp [reader?] at site
              | some reader =>
                  cases recorded? : Finite.renameOption argument keys with
                  | none => intro site; simp at site
                  | some recorded =>
                      cases site? : reader.site position with
                      | none => intro site; simp [reader?, site?] at site
                      | some siteVar =>
                          intro site
                          simp only [Option.bind_some, reader?, site?,
                            Option.map_some, Option.some.injEq] at site
                          cases site
                          have listedHere := listed 0 (by simp)
                          simp only [Nat.add_zero, List.getElem?_cons_zero] at listedHere
                          change back siteVar = _
                          rw [undoes.read table reader reader? position siteVar recorded site?
                            listedHere, varOf?_some table?,
                            Finite.rename_of_renameOption argument keys keyBack undoes.strengthen
                              recorded?]
      | none =>
          intro defined
          obtain ⟨leftResult, leftFound, rightResult, rightFound, leftDefined, rightDefined, rfl,
            rfl⟩ := found₂_some defined
          simp only [Phrase.subst,
            functionIH reading readers keys position leftDefined back keyBack final undoes
              listed.left,
            argumentIH reading readers keys _ rightDefined back keyBack final undoes listed.right]

end RePPL.Ag.Memo
