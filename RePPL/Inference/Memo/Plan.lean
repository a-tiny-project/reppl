module
public import RePPL.Ch.Syntax.Core

import RePPL.Ch.Surface.Notation
public import RePPL.Inference.Memo.Keys
public import RePPL.Ch.Meaning.Measurable.Canonical
public import RePPL.Ch.Meaning.Memo.Reconstruct.FirstIndex
public import RePPL.Ch.Meaning.Rewrite
meta import Trust.Claim

@[expose] public section

/-! # The read plan of a memo continuation

`readPlan?` abstracts the reads of a continuation whose table is its newest
variable. It walks twice: once with room for every node, to count the sites,
and once with exactly that many site variables. The plan holds the key of each
site and the continuation with each read replaced by its site variable.
The plan carries a regional law for reconstructing the continuation.

`ReadPlan.keyTensor` lays the keys into a tensor, one lane per site.
`ReadPlan.pickSubst` sends each site to the lane of the first site whose key
is equal to its own. First-occurrence lanes draw; duplicate lanes return a
synthesized closed value. If synthesis refuses, the old sampler draws at every
site.
-/

set_option autoImplicit false

namespace RePPL.Inference.Memo.Plan

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Memo.Reconstruct.FirstIndex RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision

variable {outer : Ctx} {key result : Ty}

/-- The newest variable is the table, read at keys of the enclosing context. -/
def rootReaders (count : Nat) :
    Sites.Readers (.arrow key result :: outer) (Sites count result outer) outer key
  | _, _, .head => some ⟨fun recorded => recorded, Sites.siteVar count⟩
  | _, _, .tail _ => none

/-- Every enclosing variable moves beneath the sites, and the table has no
image. -/
def rootReading (count : Nat) :
    PartialRenaming (.arrow key result :: outer) (Sites count result outer)
  | _, .head => none
  | _, .tail boundVar => some (Sites.outerVar count boundVar)

/-- A key may mention the enclosing context and nothing else. -/
def rootKeys : PartialRenaming (.arrow key result :: outer) outer
  | _, .head => none
  | _, .tail boundVar => some boundVar

structure ReadPlan {outer : Ctx} {key result : Ty} {grade : Grade} {ty : Ty}
    (continuation : Code (.arrow key result :: outer) grade ty) where
  count : Nat
  keys : Fin (count + 1) → Val outer key
  keysPure : ∀ position, Pure (keys position)
  abstracted : Code (Sites (count + 1) result outer) grade ty
  reconstruct : Meaning.Rewrite.LawRefines continuation (abstracted.subst (Sites.sitesSubst (count + 1)
    (fun position => .app (.var .head) ((keys position).weaken _))
    (fun boundVar => .var (.tail boundVar))))

variable {grade : Grade} {ty : Ty}
variable {continuation : Code (.arrow key result :: outer) grade ty}

def ReadPlan.readSubst (plan : ReadPlan continuation) :
    Substitution (Sites (plan.count + 1) result outer) (.arrow key result :: outer) :=
  Sites.sitesSubst (plan.count + 1) (fun position =>
      let selected := plan.keys position
      (ch% table ⊢ table selected : Val (.arrow key result :: outer) result)) fun boundVar =>
        .var (.tail boundVar)

def ReadPlan.refine (plan : ReadPlan continuation)
    {source : Code (.arrow key result :: outer) grade ty}
    (sourceLaw : Meaning.Rewrite.LawRefines source continuation) : ReadPlan source where
  count := plan.count
  keys := plan.keys
  keysPure := plan.keysPure
  abstracted := plan.abstracted
  reconstruct := sourceLaw.trans plan.reconstruct

private theorem root_sites_subst {count : Nat}
    {abstracted : Code (Sites (count + 1) result outer) grade ty} {keys : List (Val outer key)}
    (walked : Sites.sites continuation (rootReading (count + 1)) (rootReaders (count + 1)) rootKeys
        0 = some (abstracted, keys))
    (same : keys.length = count + 1) :
    abstracted.subst (Sites.sitesSubst (count + 1)
        (fun position : Fin (count + 1) =>
          .app (.var .head) ((keys[position.1]'(by rw [same]; exact position.2)).weaken _))
        (fun boundVar => .var (.tail boundVar))) = continuation := by
  refine Sites.sites_subst continuation _ _ _ 0 walked _ (Renaming.weaken _) keys ?_
    (fun offset _ => by rw [Nat.zero_add])
  refine ⟨?_, ?_, ?_⟩
  · intro ty boundVar image found
    cases boundVar with
    | head => cases found
    | tail boundVar =>
        cases found
        exact Sites.sitesSubst_outer (count + 1) _ _ boundVar
  · intro ty boundVar image found
    cases boundVar with
    | head => cases found
    | tail boundVar => cases found; rfl
  · intro argument result' table reader found position site recorded siteFound listed
    cases table with
    | head =>
        cases found
        obtain ⟨bounded, equal⟩ :=
          Sites.sitesSubst_site (count + 1) _ _ position site siteFound
        rw [equal]
        have entry : keys[position]'(by rw [same]; exact bounded) = recorded := by
          rw [List.getElem?_eq_getElem (by rw [same]; exact bounded)] at listed
          exact Option.some.inj listed
        simp only [entry]
        rfl
    | tail _ => cases found

def readPlan? (continuation : Code (.arrow key result :: outer) grade ty) :
    Option (ReadPlan continuation) :=
  match Sites.sites continuation (rootReading continuation.size) (rootReaders continuation.size)
      rootKeys 0 with
  | none => none
  | some (_, counted) =>
      match counted.length with
      | 0 => none
      | count + 1 =>
          match walked : Sites.sites continuation (rootReading (count + 1)) (rootReaders (count + 1)) rootKeys 0 with
          | none => none
          | some (abstracted, keys) =>
              if same : keys.length = count + 1 then
                if allPure : keys.all (fun recorded => recorded.admitted) = true then
                  some ⟨count, fun position => keys[position.1]'(by rw [same]; exact position.2),
                    fun position => List.all_eq_true.mp allPure _ (List.getElem_mem _), abstracted,
                    Meaning.Rewrite.LawRefines.of_eq (by
                      symm
                      exact root_sites_subst walked same)⟩
                else none
              else none

@[trust_claim] theorem readPlan_subst {grade : Grade} {ty : Ty}
    {continuation : Code (.arrow key result :: outer) grade ty} {plan : ReadPlan continuation}
    (planned : readPlan? continuation = some plan) :
    plan.abstracted.subst plan.readSubst = continuation := by
  unfold readPlan? at planned
  revert planned
  cases Sites.sites continuation (rootReading continuation.size) (rootReaders continuation.size)
      rootKeys 0 with
  | none => intro planned; cases planned
  | some first =>
      simp only
      cases first.2.length with
      | zero => intro planned; cases planned
      | succ count =>
          simp only
          split
          · intro planned; cases planned
          · rename_i abstracted keys walked
            split
            · rename_i same
              split
              · intro planned
                cases planned
                exact root_sites_subst walked same
              · intro planned; cases planned
            · intro planned; cases planned

/-! ### The keys as a tensor -/

/-- The lane condition and key of one site. -/
def keyArm {count : Nat} (keys : Fin (count + 1) → Val outer key)
    (keysPure : ∀ position, Pure (keys position)) (position : Fin (count + 1)) :
    Keys.Arm (.index [count + 1] :: outer) key where
  condition :=
    let selected := (position, ())
    ch% lane ⊢ lane == selected
  value := (keys position).weaken _
  conditionPure := rfl
  valuePure := ((keys position).admitted_rename (Renaming.weaken _)).trans (keysPure position)

/-- One lane per site, holding that site's key. -/
def ReadPlan.keyTensor (plan : ReadPlan continuation) : Val outer (.tensor [plan.count + 1] key) :=
  let selected := Keys.firstMatch
    ((List.finRange (plan.count + 1)).map (keyArm plan.keys plan.keysPure))
    ((plan.keys (Fin.last plan.count)).weaken _)
  ch% tabulate fun lane => selected

/-! ### Each site's first lane -/

/-- The table's lanes, as the newest variable. -/
abbrev Lanes (count : Nat) (result : Ty) (outer : Ctx) : Ctx := .tensor [count + 1] result :: outer

/-- One lane of the table's lanes. -/
def laneRead {count : Nat} (lane : Fin (count + 1)) : Val (Lanes count result outer) result :=
  let selected := (lane, ())
  ch% lanes ⊢ lanes[selected]

theorem laneRead_pure {count : Nat} (resultTotal : result.total = true) (lane : Fin (count + 1)) :
    Pure (laneRead (result := result) (outer := outer) lane) :=
  Bool.and_eq_true_iff.mpr ⟨resultTotal, rfl⟩

/-- Whether the site at `other` has the key of the site at `position`, and the
lane of `other`. -/
def pickArm (plan : ReadPlan continuation) (keyType : Key key)
    (resultTotal : result.total = true)
    (position other : Fin (plan.count + 1)) : Keys.Arm (Lanes plan.count result outer) result where
  condition := Keys.keyEq keyType ((plan.keys other).weaken _)
    ((plan.keys position).weaken _)
  value := laneRead other
  conditionPure := Keys.keyEq_pure keyType
    (((plan.keys other).admitted_rename (Renaming.weaken _)).trans (plan.keysPure other))
    (((plan.keys position).admitted_rename (Renaming.weaken _)).trans (plan.keysPure position))
  valuePure := laneRead_pure resultTotal other

/-- A site reads the lane of the first site whose key equals its own. -/
def ReadPlan.pick (plan : ReadPlan continuation) (keyType : Key key)
    (resultTotal : result.total = true)
    (position : Fin (plan.count + 1)) : Val (Lanes plan.count result outer) result :=
  Keys.firstMatch
    ((List.finRange (plan.count + 1)).map (pickArm plan keyType resultTotal position))
    (laneRead position)

/-- Each site variable read from its first lane, and each enclosing variable
beneath the lanes. -/
def ReadPlan.pickSubst (plan : ReadPlan continuation) (keyType : Key key)
    (resultTotal : result.total = true) :
    Substitution (Sites (plan.count + 1) result outer) (Lanes plan.count result outer) :=
  Sites.sitesSubst (plan.count + 1) (plan.pick keyType resultTotal) fun boundVar =>
    .var (.tail boundVar)

/-- The rewritten program: one body draw per site, as a `vmap` over the keys,
then the abstracted continuation with each site read from its first lane. -/
def ReadPlan.program (plan : ReadPlan continuation) (keyType : Key key)
    (resultTotal : result.total = true)
    (body : Code (key :: outer) .prob result) : Code outer (Grade.join .prob grade) ty :=
  let continuation := plan.abstracted.subst (plan.pickSubst keyType resultTotal)
  ch% do
    let lanes ← vmap plan.keyTensor fun key => body
    continuation

/-- Each lane carries its position beside its key, so equal keys can take
different branches without drawing at duplicate positions. -/
def ReadPlan.indexedKeys (plan : ReadPlan continuation) :
    Val outer (.tensor [plan.count + 1] (.product (.index [plan.count + 1]) key)) :=
  ch% tabulate fun lane => (lane, plan.keyTensor[lane])

/-- The first position with the lane's key. The current position is the
fallback and is itself always a match on a lane of `indexedKeys`. -/
def ReadPlan.firstAt (plan : ReadPlan continuation) (keyType : Key key) :
    Val (.product (.index [plan.count + 1]) key :: outer) (.index [plan.count + 1]) :=
  firstIndex (List.finRange (plan.count + 1))
    (fun other =>
      Keys.keyEq keyType ((plan.keys other).weaken _) (ch% payload ⊢ payload.2))
    (ch% payload ⊢ payload.1)

/-- The original body's key comes from the lane payload. -/
def indexedKeySubst (extent : Nat) :
    Substitution (key :: outer) (.product (.index [extent]) key :: outer)
  | _, .head => ch% payload ⊢ payload.2
  | _, .tail boundVar => .var (.tail boundVar)

/-- Draw at a first occurrence and return the synthesized value at every
other lane. The code case executes only its selected branch. -/
def ReadPlan.firstBody (plan : ReadPlan continuation) (keyType : Key key)
    (canonical : Canonical result)
    (body : Code (key :: outer) .prob result) :
    Code (.product (.index [plan.count + 1]) key :: outer) .prob result :=
  let first := plan.firstAt keyType
  let draw := body.subst (indexedKeySubst (plan.count + 1))
  let fallback := canonical.inContext (.product (.index [plan.count + 1]) key :: outer)
  ch% payload ⊢ if first == payload.1 then draw else pure fallback

/-- The first-occurrence sampler keeps one lane per site, with deterministic
unused lanes and one body draw per distinct key. -/
def ReadPlan.firstProgram (plan : ReadPlan continuation) (keyType : Key key)
    (resultTotal : result.total = true)
    (canonical : Canonical result) (body : Code (key :: outer) .prob result) :
    Code outer (Grade.join .prob grade) ty :=
  let draw := plan.firstBody keyType canonical body
  let continuation := plan.abstracted.subst (plan.pickSubst keyType resultTotal)
  ch% do
    let lanes ← vmap plan.indexedKeys fun payload => draw
    continuation

def ReadPlan.rewrite (plan : ReadPlan continuation) (keyType : Key key)
    (resultTotal : result.total = true)
    (body : Code (key :: outer) .prob result) : Code outer (Grade.join .prob grade) ty :=
  match Canonical.synthesize? result with
  | some canonical => plan.firstProgram keyType resultTotal canonical body
  | none => plan.program keyType resultTotal body

/-- Rewrite a memo allocation whose continuation only reads the table at keys
from the enclosing context. -/
def memReads? : {grade : Grade} → {ty : Ty} → Code outer grade ty → Option (Code outer grade ty)
  | _, _, .bind (.mem (result := value) keyType body) continuation =>
      if resultTotal : value.total = true then
        (readPlan? continuation).map fun plan => plan.rewrite keyType resultTotal body
      else none
  | _, _, _ => none

/-- How many read sites `memReads?` gives a lane each, where it rewrites. -/
def memReadsSites? : {grade : Grade} → {ty : Ty} → Code outer grade ty → Option Nat
  | _, _, .bind (.mem _ _) continuation => (readPlan? continuation).map fun plan => plan.count + 1
  | _, _, _ => none

end RePPL.Inference.Memo.Plan
