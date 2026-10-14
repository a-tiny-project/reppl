import RePPL.Ag.Memo.Keys
import RePPL.Ch.Canonical
import RePPL.Ch.First
import Trust.Claim

/-! # The read plan of a memo continuation

`readPlan?` abstracts the reads of a continuation whose table is its newest
variable. It walks twice: once with room for every node, to count the sites,
and once with exactly that many site variables. The plan holds the key of each
site and the continuation with each read replaced by its site variable.
`readPlan_subst` says that substituting the reads back gives the continuation.

`ReadPlan.keyTensor` lays the keys into a tensor, one lane per site.
`ReadPlan.pickSubst` sends each site to the lane of the first site whose key
is equal to its own. First-occurrence lanes draw; duplicate lanes return a
synthesized closed value. If synthesis refuses, the old sampler draws at every
site.
-/

set_option autoImplicit false

namespace RePPL.Ag.Memo

open RePPL.Ch RePPL.Ch.Semantics

variable {outer : Ctx} {key result : Ty}

/-- The newest variable is the table, read at keys of the enclosing context. -/
def rootReaders (count : Nat) :
    Readers (.arrow key result :: outer) (Sites count result outer) outer key
  | _, _, .head => some ⟨fun recorded => recorded, siteVar count⟩
  | _, _, .tail _ => none

/-- Every enclosing variable moves beneath the sites, and the table has no
image. -/
def rootReading (count : Nat) :
    Finite.PartialRenaming (.arrow key result :: outer) (Sites count result outer)
  | _, .head => none
  | _, .tail boundVar => some (outerVar count boundVar)

/-- A key may mention the enclosing context and nothing else. -/
def rootKeys : Finite.PartialRenaming (.arrow key result :: outer) outer
  | _, .head => none
  | _, .tail boundVar => some boundVar

/-- A continuation's reads: at least one site, the key of each, and the
continuation with each read replaced by its site variable. -/
structure ReadPlan (outer : Ctx) (key result : Ty) (grade : Grade) (ty : Ty) where
  count : Nat
  keys : Fin (count + 1) → Val outer key
  keysPure : ∀ position, Pure (keys position)
  abstracted : Code (Sites (count + 1) result outer) grade ty

/-- Abstract the reads of a continuation, or refuse: the table is used other
than by a read, a key mentions a binder inside the continuation, or there is
no read. -/
def readPlan? {grade : Grade} {ty : Ty} (continuation : Code (.arrow key result :: outer) grade ty) :
    Option (ReadPlan outer key result grade ty) :=
  match sites continuation (rootReading continuation.size) (rootReaders continuation.size)
      rootKeys 0 with
  | none => none
  | some (_, counted) =>
      match counted.length with
      | 0 => none
      | count + 1 =>
          match sites continuation (rootReading (count + 1)) (rootReaders (count + 1)) rootKeys 0 with
          | none => none
          | some (abstracted, keys) =>
              if same : keys.length = count + 1 then
                if allPure : keys.all (fun recorded => recorded.admitted) = true then
                  some ⟨count, fun position => keys[position.1]'(by rw [same]; exact position.2),
                    fun position => List.all_eq_true.mp allPure _ (List.getElem_mem _),
                    abstracted⟩
                else none
              else none

/-- Each site variable read at its key, and each enclosing variable beneath
the table. -/
def ReadPlan.readSubst {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty) :
    Substitution (Sites (plan.count + 1) result outer) (.arrow key result :: outer) :=
  sitesSubst (plan.count + 1) (fun position => .app (.var .head) ((plan.keys position).weaken _))
    fun boundVar => .var (.tail boundVar)

@[trust_claim] theorem readPlan_subst {grade : Grade} {ty : Ty}
    {continuation : Code (.arrow key result :: outer) grade ty}
    {plan : ReadPlan outer key result grade ty} (planned : readPlan? continuation = some plan) :
    plan.abstracted.subst plan.readSubst = continuation := by
  unfold readPlan? at planned
  revert planned
  cases sites continuation (rootReading continuation.size) (rootReaders continuation.size)
      rootKeys 0 with
  | none => intro planned; cases planned
  | some first =>
      simp only
      cases first.2.length with
      | zero => intro planned; cases planned
      | succ count =>
          simp only
          cases walked : sites continuation (rootReading (count + 1)) (rootReaders (count + 1))
              rootKeys 0 with
          | none => intro planned; cases planned
          | some pair =>
              simp only
              split
              · rename_i same
                split
                · intro planned
                  cases planned
                  refine sites_subst continuation _ _ _ 0 walked _ (Renaming.weaken _) pair.2 ?_
                    (fun offset _ => by rw [Nat.zero_add])
                  refine ⟨?_, ?_, ?_⟩
                  · intro ty boundVar image found
                    cases boundVar with
                    | head => cases found
                    | tail boundVar =>
                        cases found
                        exact sitesSubst_outer (count + 1) _ _ boundVar
                  · intro ty boundVar image found
                    cases boundVar with
                    | head => cases found
                    | tail boundVar => cases found; rfl
                  · intro argument result' table reader found position site recorded siteFound
                      listed
                    cases table with
                    | head =>
                        cases found
                        obtain ⟨bounded, equal⟩ :=
                          sitesSubst_site (count + 1) _ _ position site siteFound
                        rw [ReadPlan.readSubst, equal]
                        have entry : pair.2[position]'(by rw [same]; exact bounded) = recorded := by
                          rw [List.getElem?_eq_getElem (by rw [same]; exact bounded)] at listed
                          exact Option.some.inj listed
                        simp only [entry]
                        rfl
                    | tail _ => cases found
                · intro planned; cases planned
              · intro planned; cases planned

/-! ### The keys as a tensor -/

/-- The lane condition and key of one site. -/
def keyArm {count : Nat} (keys : Fin (count + 1) → Val outer key)
    (keysPure : ∀ position, Pure (keys position)) (position : Fin (count + 1)) :
    Arm (.index [count + 1] :: outer) key where
  condition := .indexEq (.var .head) (.literal (.index [count + 1]) (position, ()))
  value := (keys position).weaken _
  conditionPure := rfl
  valuePure := ((keys position).admitted_rename (Renaming.weaken _)).trans (keysPure position)

/-- One lane per site, holding that site's key. -/
def ReadPlan.keyTensor {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty) :
    Val outer (.tensor [plan.count + 1] key) :=
  .tabulate (firstMatch ((List.finRange (plan.count + 1)).map (keyArm plan.keys plan.keysPure))
    ((plan.keys (Fin.last plan.count)).weaken _))

/-! ### Each site's first lane -/

/-- The table's lanes, as the newest variable. -/
abbrev Lanes (count : Nat) (result : Ty) (outer : Ctx) : Ctx :=
  .tensor [count + 1] result :: outer

/-- One lane of the table's lanes. -/
def laneRead {count : Nat} (lane : Fin (count + 1)) : Val (Lanes count result outer) result :=
  .tensorIndex (.var .head) (.literal (.index [count + 1]) (lane, ()))

theorem laneRead_pure {count : Nat} (resultTotal : result.total = true) (lane : Fin (count + 1)) :
    Pure (laneRead (result := result) (outer := outer) lane) :=
  Bool.and_eq_true_iff.mpr ⟨resultTotal, rfl⟩

/-- Whether the site at `other` has the key of the site at `position`, and the
lane of `other`. -/
def pickArm {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true)
    (position other : Fin (plan.count + 1)) : Arm (Lanes plan.count result outer) result where
  condition := keyEq keyType comparable ((plan.keys other).weaken _)
    ((plan.keys position).weaken _)
  value := laneRead other
  conditionPure := keyEq_pure keyType comparable
    (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
    (((plan.keys position).admitted_rename (Renaming.weaken _)).trans (plan.keysPure position))
  valuePure := laneRead_pure resultTotal other

/-- A site reads the lane of the first site whose key equals its own. -/
def ReadPlan.pick {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true)
    (position : Fin (plan.count + 1)) : Val (Lanes plan.count result outer) result :=
  firstMatch ((List.finRange (plan.count + 1)).map
    (pickArm plan keyType comparable resultTotal position))
    (laneRead position)

/-- Each site variable read from its first lane, and each enclosing variable
beneath the lanes. -/
def ReadPlan.pickSubst {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) :
    Substitution (Sites (plan.count + 1) result outer) (Lanes plan.count result outer) :=
  sitesSubst (plan.count + 1) (plan.pick keyType comparable resultTotal) fun boundVar => .var (.tail boundVar)

/-- The rewritten program: one body draw per site, as a `vmap` over the keys,
then the abstracted continuation with each site read from its first lane. -/
def ReadPlan.program {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) (body : Code (key :: outer) .prob result) :
    Code outer (Grade.join .prob grade) ty :=
  .bind (.vmap plan.keyTensor body)
    (plan.abstracted.subst (plan.pickSubst keyType comparable resultTotal))

/-- Each lane carries its position beside its key, so equal keys can take
different branches without drawing at duplicate positions. -/
def ReadPlan.indexedKeys {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty) :
    Val outer (.tensor [plan.count + 1] (.product (.index [plan.count + 1]) key)) :=
  .tabulate (.pair (.var .head) (.tensorIndex (plan.keyTensor.weaken _) (.var .head)))

/-- The first position with the lane's key. The current position is the
fallback and is itself always a match on a lane of `indexedKeys`. -/
def ReadPlan.firstAt {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true) :
    Val (.product (.index [plan.count + 1]) key :: outer) (.index [plan.count + 1]) :=
  firstIndex (List.finRange (plan.count + 1))
    (fun other => keyEq keyType comparable ((plan.keys other).weaken _)
      (.projectSecond (.var .head))) (.projectFirst (.var .head))

/-- The original body's key comes from the lane payload. -/
def indexedKeySubst (extent : Nat) :
    Substitution (key :: outer) (.product (.index [extent]) key :: outer)
  | _, .head => .projectSecond (.var .head)
  | _, .tail boundVar => .var (.tail boundVar)

/-- Draw at a first occurrence and return the synthesized value at every
other lane. The code case executes only its selected branch. -/
def ReadPlan.firstBody {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    (canonical : Canonical result) (body : Code (key :: outer) .prob result) :
    Code (.product (.index [plan.count + 1]) key :: outer) .prob result :=
  Code.ite (.indexEq (plan.firstAt keyType comparable) (.projectFirst (.var .head)))
    (body.subst (indexedKeySubst (plan.count + 1))) (.ret (canonical.inContext _))

/-- The first-occurrence sampler keeps one lane per site, with deterministic
unused lanes and one body draw per distinct key. -/
def ReadPlan.firstProgram {grade : Grade} {ty : Ty} (plan : ReadPlan outer key result grade ty)
    (keyType : Key key) (comparable : Comparable keyType = true)
    (resultTotal : result.total = true) (canonical : Canonical result)
    (body : Code (key :: outer) .prob result) : Code outer (Grade.join .prob grade) ty :=
  .bind (.vmap plan.indexedKeys (plan.firstBody keyType comparable canonical body))
    (plan.abstracted.subst (plan.pickSubst keyType comparable resultTotal))

/-- Rewrite a memo allocation whose continuation only reads the table at keys
from the enclosing context. -/
def memReads? : {grade : Grade} → {ty : Ty} → Code outer grade ty → Option (Code outer grade ty)
  | _, _, .bind (.mem (result := value) keyType body) continuation =>
      if comparable : Comparable keyType = true then
        if resultTotal : value.total = true then
          (readPlan? continuation).map fun plan =>
            match Canonical.synthesize? value with
            | some canonical => plan.firstProgram keyType comparable resultTotal canonical body
            | none => plan.program keyType comparable resultTotal body
        else none
      else none
  | _, _, _ => none

/-- How many read sites `memReads?` gives a lane each, where it rewrites. -/
def memReadsSites? : {grade : Grade} → {ty : Ty} → Code outer grade ty → Option Nat
  | _, _, .bind (.mem _ _) continuation => (readPlan? continuation).map fun plan => plan.count + 1
  | _, _, _ => none

end RePPL.Ag.Memo
