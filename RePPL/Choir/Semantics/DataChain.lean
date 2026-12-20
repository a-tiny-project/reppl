module
public import RePPL.Choir.Dialect
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Dialect.Value
public import RePPL.Ch.Exact.Table.Bind
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.DataChain

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type

def fieldTypeAlgebra :
    TyFold.Lazy.Algebra (fun _ => Unit) (fun _ => Nat → Nat → Ty) (fun _ => Nat → Ty) where
  unit := ()
  bool := ()
  atom := ()
  nat := ()
  real := fun _ => ()
  index := fun _ => ()
  product := fun _ _ _ _ => ()
  sum := fun _ _ _ _ => ()
  arrow := fun _ _ _ _ => ()
  tensor := fun _ _ _ => ()
  thunk := fun _ _ _ => ()
  data := fun _ _ _ _ => ()
  fieldsNil := fun _ _ => .unit
  fieldsCons := fun _ _ head tail sort ctor =>
    match sort with
    | 0 => head () ctor
    | sort + 1 => tail () sort ctor
  listNil := fun _ => .unit
  listCons := fun field _ _ tail ctor =>
    match ctor with
    | 0 => field
    | ctor + 1 => tail () ctor

def fieldListType {ctors : List (List Nat)} (fields : FieldList ctors) : Nat → Ty :=
  TyFold.Lazy.walkList fieldTypeAlgebra fields

def fieldType {children : Children} (fields : Fields children) (sort ctor : Nat) : Ty :=
  fieldListType (fields.at sort) ctor

def fieldValueAlgebra :
    TyFold.Lazy.Algebra (fun _ => Unit)
      (fun fields =>
        (sort ctor : Nat) →
          Dialect.Value.FieldsValue fields sort ctor →
          Dialect.Value (fieldType fields sort ctor))
      (fun fields =>
        (ctor : Nat) →
          Dialect.Value.FieldListValue fields ctor →
          Dialect.Value (fieldListType fields ctor)) where
  unit := ()
  bool := ()
  atom := ()
  nat := ()
  real := fun _ => ()
  index := fun _ => ()
  product := fun _ _ _ _ => ()
  sum := fun _ _ _ _ => ()
  arrow := fun _ _ _ _ => ()
  tensor := fun _ _ _ => ()
  thunk := fun _ _ _ => ()
  data := fun _ _ _ _ => ()
  fieldsNil := fun _ _ value => value
  fieldsCons := fun _ _ head tail sort ctor =>
    match sort with
    | 0 => head () ctor
    | sort + 1 => tail () sort ctor
  listNil := fun _ value => value
  listCons := fun _ _ _ tail ctor =>
    match ctor with
    | 0 => id
    | ctor + 1 => tail () ctor

def fieldValue {children : Children} (fields : Fields children) :
    (sort ctor : Nat) →
      Dialect.Value.FieldsValue fields sort ctor →
      Dialect.Value (fieldType fields sort ctor) :=
  TyFold.Lazy.walkFields fieldValueAlgebra fields

structure Spec (children : Children) (fields : Fields children) where
  rootSort : Nat
  state : Ty
  capture : Ty
  regions : ∀ sort, (Children.signature children).Ctor sort → Option Dialect.Region

def Spec.argument {children : Children} {fields : Fields children} (spec : Spec children fields)
    (sort ctor : Nat) : Ty :=
  .product spec.capture (.product (fieldType fields sort ctor) spec.state)

def Spec.branchSupported {children : Children} {fields : Fields children}
    (spec : Spec children fields) (carried : Ty → Bool) (regionSupported : Dialect.Region → Bool)
    (sort : Nat) (ctor : (Children.signature children).Ctor sort) : Bool :=
  carried (fieldType fields sort ctor.val) &&
    match (Children.signature children).arity sort ctor, spec.regions sort ctor with
    | 0, none => true
    | 1, some region =>
        region.argument == some (spec.argument sort ctor.val) && regionSupported region
    | _, _ => false

def Spec.supported {children : Children} {fields : Fields children} (spec : Spec children fields)
    (carried : Ty → Bool) (regionSupported : Dialect.Region → Bool) : Bool :=
  decide (spec.rootSort < children.length) &&
    carried spec.state &&
    carried spec.capture &&
    (List.range children.length).all fun sort =>
      (List.finRange (Children.ctors children sort).length).all fun ctor =>
        spec.branchSupported carried regionSupported sort ctor

structure Site (children : Children) where
  sort : Nat
  ctor : (Children.signature children).Ctor sort
  deriving DecidableEq

def Spec.sites {children : Children} {fields : Fields children} (_spec : Spec children fields) :
    List (Site children) :=
  (List.range children.length).flatMap fun sort =>
    (List.finRange (Children.ctors children sort).length).map fun ctor => ⟨sort, ctor⟩

def Spec.preceding {children : Children} {fields : Fields children} (spec : Spec children fields)
    (site : Site children) : List Dialect.Region :=
  (spec.sites.takeWhile fun before => before != site).filterMap fun before =>
    spec.regions before.sort before.ctor

def Spec.regionOffset {children : Children} {fields : Fields children} (spec : Spec children fields)
    (site : Site children) : Nat :=
  Dialect.Region.levelsOf (spec.preceding site)

abbrev Interpreter (children : Children) :=
  Site children →
    Dialect.Region →
    Dialect.Value.Entry →
    (result : Ty) →
    Option (Exact.Table (Dialect.Value result))

def step {children : Children} {fields : Fields children} (spec : Spec children fields)
    (interpret : Interpreter children) (captured : Dialect.Value spec.capture) (sort : Nat)
    (ctor : (Children.signature children).Ctor sort)
    (field : Dialect.Value.FieldsValue fields sort ctor.val) (state : Dialect.Value spec.state) :
    Option (Exact.Table (Dialect.Value spec.state)) := do
  let region ← spec.regions sort ctor
  if region.argument == some (spec.argument sort ctor.val) then
    interpret ⟨sort, ctor⟩ region
      ⟨spec.argument sort ctor.val, (captured, fieldValue fields sort ctor.val field, state)⟩
      spec.state
  else none

def run {children : Children} {fields : Fields children} (spec : Spec children fields)
    (interpret : Interpreter children) (captured : Dialect.Value spec.capture) :
    {sort : Nat} →
      Dialect.Value (.data children fields sort) →
      Dialect.Value spec.state →
      Option (Exact.Table (Dialect.Value spec.state))
  | _, .node ctor field kids, state =>
      if nonleaf : 0 < (Children.signature children).arity _ ctor then
        if (Children.signature children).arity _ ctor == 1 then
          (step spec interpret captured _ ctor field state).bind fun outcomes =>
            Exact.Table.Bind.bindTable? outcomes fun next =>
              run spec interpret captured (kids ⟨0, nonleaf⟩) next
        else none
      else some (Exact.Table.dirac state)

structure Operation (children : Children) (fields : Fields children) where
  spec : Spec children fields
  root : Nat
  initial : Nat
  captures : Nat

def Spec.regionList {children : Children} {fields : Fields children} (spec : Spec children fields) :
    List Dialect.Region :=
  (List.range children.length).flatMap fun sort =>
    (List.finRange (Children.ctors children sort).length).filterMap fun ctor =>
      spec.regions sort ctor

def Operation.toOp {children : Children} {fields : Fields children}
    (operation : Operation children fields) : Dialect.Op :=
  .mk .dataChain [operation.root, operation.initial, operation.captures] operation.spec.state []
    operation.spec.regionList

mutual
def sameOp : Dialect.Op → Dialect.Op → Bool
  | .mk name args result attrs regions, .mk otherName otherArgs otherResult otherAttrs otherRegions =>
      name == otherName &&
        args == otherArgs &&
        result == otherResult &&
        attrs == otherAttrs &&
        sameRegions regions otherRegions
termination_by left _ => 2 * left.size
decreasing_by all_goals (simp_all only [Dialect.Op.size] <;> omega)

def sameRegion : Dialect.Region → Dialect.Region → Bool
  | .mk arg body result, .mk otherArg otherBody otherResult =>
      arg == otherArg && result == otherResult && sameOps body otherBody
termination_by left _ => 2 * left.size
decreasing_by all_goals (simp_all only [Dialect.Region.size] <;> omega)

def sameOps : List Dialect.Op → List Dialect.Op → Bool
  | [], [] => true
  | op :: rest, other :: others => sameOp op other && sameOps rest others
  | _, _ => false
termination_by left _ => 2 * Dialect.Op.sizes left + 1
decreasing_by all_goals (cases op <;> simp_all only [Dialect.Op.sizes, Dialect.Op.size] <;> omega)

def sameRegions : List Dialect.Region → List Dialect.Region → Bool
  | [], [] => true
  | region :: rest, other :: others => sameRegion region other && sameRegions rest others
  | _, _ => false
termination_by left _ => 2 * Dialect.Region.sizes left + 1
decreasing_by all_goals (cases region <;> simp_all only [Dialect.Region.sizes, Dialect.Region.size] <;> omega)
end

mutual
theorem sameOp_iff (left right : Dialect.Op) : sameOp left right = true ↔ left = right := by
  cases left with
  | mk name args result attrs regions =>
      cases right with
      | mk otherName otherArgs otherResult otherAttrs otherRegions =>
          simp only [sameOp, Bool.and_eq_true, beq_iff_eq]
          rw [sameRegions_iff regions otherRegions]
          simp [and_assoc]
termination_by 2 * left.size
decreasing_by all_goals (simp_all only [Dialect.Op.size] <;> omega)

theorem sameRegion_iff (left right : Dialect.Region) :
    sameRegion left right = true ↔ left = right := by
  cases left with
  | mk arg body result =>
      cases right with
      | mk otherArg otherBody otherResult =>
          simp only [sameRegion, Bool.and_eq_true, beq_iff_eq]
          rw [sameOps_iff body otherBody]
          simp [and_assoc, and_left_comm, and_comm]
termination_by 2 * left.size
decreasing_by all_goals (simp_all only [Dialect.Region.size] <;> omega)

theorem sameOps_iff (left right : List Dialect.Op) : sameOps left right = true ↔ left = right := by
  cases left with
  | nil => cases right <;> simp [sameOps]
  | cons op rest =>
      cases right with
      | nil => simp [sameOps]
      | cons other others =>
          simp only [sameOps, Bool.and_eq_true]
          rw [sameOp_iff op other, sameOps_iff rest others]
          simp
termination_by 2 * Dialect.Op.sizes left + 1
decreasing_by all_goals (cases op <;> simp_all only [Dialect.Op.sizes, Dialect.Op.size] <;> omega)

theorem sameRegions_iff (left right : List Dialect.Region) :
    sameRegions left right = true ↔ left = right := by
  cases left with
  | nil => cases right <;> simp [sameRegions]
  | cons region rest =>
      cases right with
      | nil => simp [sameRegions]
      | cons other others =>
          simp only [sameRegions, Bool.and_eq_true]
          rw [sameRegion_iff region other, sameRegions_iff rest others]
          simp
termination_by 2 * Dialect.Region.sizes left + 1
decreasing_by all_goals (cases region <;> simp_all only [Dialect.Region.sizes, Dialect.Region.size] <;> omega)
end

instance : DecidableEq Dialect.Op :=
  fun left right =>
    if same : sameOp left right = true then isTrue ((sameOp_iff left right).mp same)
    else isFalse (fun equal => same ((sameOp_iff left right).mpr equal))

instance : DecidableEq Dialect.Region :=
  fun left right =>
    if same : sameRegion left right = true then isTrue ((sameRegion_iff left right).mp same)
    else isFalse (fun equal => same ((sameRegion_iff left right).mpr equal))

def Spec.unarySites {children : Children} {fields : Fields children} (spec : Spec children fields) :
    List (Site children) :=
  spec.sites.filter fun site => (Children.signature children).arity site.sort site.ctor == 1

def Spec.fromRegions {children : Children} {fields : Fields children} (rootSort : Nat)
    (state capture : Ty) (regions : List Dialect.Region) : Spec children fields :=
  let empty : Spec children fields := ⟨rootSort, state, capture, fun _ _ => none⟩
  { empty with
    regions := fun sort ctor =>
      if (Children.signature children).arity sort ctor == 1 then
        regions[(empty.unarySites.takeWhile fun site => site != ⟨sort, ctor⟩).length]?
      else none }

structure Decoded (raw : Dialect.Op) where
  children : Children
  fields : Fields children
  operation : Operation children fields
  shape : operation.spec.supported (fun _ => true) (fun _ => true) = true
  roundtrip : operation.toOp = raw

def decodeAlgebra (store : Dialect.Value.Store) (raw : Dialect.Op) (root initial captures : Nat)
    (state : Ty) (regions : List Dialect.Region) :
    TyFold.Lazy.Algebra (fun _ => Option (Decoded raw)) (fun _ => Unit) (fun _ => Unit) where
  unit := none
  bool := none
  atom := none
  nat := none
  real := fun _ => none
  index := fun _ => none
  product := fun _ _ _ _ => none
  sum := fun _ _ _ _ => none
  arrow := fun _ _ _ _ => none
  tensor := fun _ _ _ => none
  thunk := fun _ _ _ => none
  data := fun children fields rootSort _ => do
    let _ ← store.read initial state
    let captureEntry ← store captures
    let spec : Spec children fields := Spec.fromRegions rootSort state captureEntry.ty regions
    let operation : Operation children fields := ⟨spec, root, initial, captures⟩
    if supported : spec.supported (fun _ => true) (fun _ => true) = true then
      if same : operation.toOp = raw then some ⟨children, fields, operation, supported, same⟩
      else none
    else none
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def decode (store : Dialect.Value.Store) (raw : Dialect.Op) : Option (Decoded raw) := do
  match raw with
  | .mk .dataChain [root, initial, captures] state [] regions =>
      let rootEntry ← store root
      TyFold.Lazy.walk (decodeAlgebra store raw root initial captures state regions) rootEntry.ty
  | _ => none

theorem decode_toOp (store : Dialect.Value.Store) (raw : Dialect.Op) :
    (decode store raw).map (fun decoded => decoded.operation.toOp) =
      (decode store raw).map (fun _ => raw) := by
  cases success : decode store raw with
  | none => rfl
  | some decoded => exact congrArg some decoded.roundtrip

theorem region_size_le {region : Dialect.Region} {regions : List Dialect.Region}
    (member : region ∈ regions) : region.size ≤ Dialect.Region.sizes regions := by
  induction regions with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      simp only [Dialect.Region.sizes]
      rcases member with same | member
      · subst first; omega
      · have := ih member; omega

theorem ctors_empty {children : Children} {sort : Nat} (outside : children.length ≤ sort) :
    Children.ctors children sort = [] := by
  induction children generalizing sort with
  | nil => rfl
  | cons head tail ih =>
      cases sort with
      | zero => simp at outside
      | succ sort => exact ih (by simpa using outside)

theorem Site.sort_lt {children : Children} (site : Site children) :
    site.sort < children.length := by
  by_cases inside : site.sort < children.length
  · exact inside
  · have empty := ctors_empty (children := children) (sort := site.sort) (by omega)
    have ctorBound := site.ctor.isLt
    simp [empty] at ctorBound

theorem Site.mem_sites {children : Children} {fields : Fields children} (site : Site children)
    (spec : Spec children fields) : site ∈ spec.sites := by
  have bound := site.sort_lt
  exact List.mem_flatMap.mpr
    ⟨site.sort, List.mem_range.mpr bound, List.mem_map.mpr ⟨site.ctor, List.mem_finRange _, rfl⟩⟩

theorem region_mem_regionList {children : Children} {fields : Fields children}
    (spec : Spec children fields) (site : Site children) (present : site ∈ spec.sites)
    (region : Dialect.Region) (selected : spec.regions site.sort site.ctor = some region) :
    region ∈ spec.regionList := by
  have : region ∈ spec.sites.filterMap (fun site => spec.regions site.sort site.ctor) :=
    List.mem_filterMap.mpr ⟨site, present, selected⟩
  simpa [Spec.sites, Spec.regionList, List.filterMap_flatMap, List.filterMap_map] using this

theorem Decoded.regions_eq {raw : Dialect.Op} (decoded : Decoded raw) :
    decoded.operation.spec.regionList = raw.regions :=
  congrArg Dialect.Op.regions decoded.roundtrip

theorem recoverRegions {α β : Type} [DecidableEq α] (select : α → Bool) (region : α → Option β) :
    ∀ (sites : List α),
      (∀ site ∈ sites, select site = (region site).isSome) →
        ∀ site ∈ sites,
          (if select site then
            (sites.filterMap region)[((sites.filter select).takeWhile fun before => before != site).length]?
          else none) = region site := by
  intro sites
  induction sites with
  | nil => intro consistent site member; simp at member
  | cons first rest ih =>
      intro consistent site member
      have firstConsistent := consistent first (by simp)
      have tailConsistent : ∀ site ∈ rest, select site = (region site).isSome := fun site member =>
        consistent site (List.mem_cons_of_mem first member)
      by_cases same : first = site
      · subst first
        cases found : region site with
        | none =>
            have off : select site = false := by simpa [found] using firstConsistent
            simp [off]
        | some value =>
            have on : select site = true := by simpa [found] using firstConsistent
            simp [on, found]
      · have tailMember : site ∈ rest := by simpa [same, eq_comm] using member
        have recovered := ih tailConsistent site tailMember
        cases found : region first with
        | none =>
            have off : select first = false := by simpa [found] using firstConsistent
            simpa [off, found] using recovered
        | some value =>
            have on : select first = true := by simpa [found] using firstConsistent
            simpa [on, found, same] using recovered

theorem Spec.regionList_eq {children : Children} {fields : Fields children}
    (spec : Spec children fields) :
    spec.regionList = spec.sites.filterMap (fun site => spec.regions site.sort site.ctor) := by
  simp only [Spec.regionList, Spec.sites, List.filterMap_flatMap, List.filterMap_map]
  rfl

theorem Spec.unary_region {children : Children} {fields : Fields children}
    (spec : Spec children fields)
    (supported : spec.supported (fun _ => true) (fun _ => true) = true) (site : Site children) :
    ((Children.signature children).arity site.sort site.ctor == 1) =
      (spec.regions site.sort site.ctor).isSome := by
  have branch : spec.branchSupported (fun _ => true) (fun _ => true) site.sort site.ctor = true :=
    List.all_eq_true.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp supported).2 site.sort
        (List.mem_range.mpr site.sort_lt))
      site.ctor (List.mem_finRange _)
  simp only [Spec.branchSupported, Bool.true_and, Bool.and_true] at branch
  split at branch <;> simp_all

theorem Spec.fromRegions_eq {children : Children} {fields : Fields children}
    (spec : Spec children fields)
    (supported : spec.supported (fun _ => true) (fun _ => true) = true) :
    Spec.fromRegions spec.rootSort spec.state spec.capture spec.regionList = spec := by
  have same : (Spec.fromRegions (fields := fields) spec.rootSort spec.state spec.capture
        spec.regionList).regions = spec.regions := by
    funext sort ctor
    have recovered := recoverRegions
      (fun site : Site children => (Children.signature children).arity site.sort site.ctor == 1)
      (fun site => spec.regions site.sort site.ctor) spec.sites
      (fun site _ => spec.unary_region supported site) ⟨sort, ctor⟩
      ((⟨sort, ctor⟩ : Site children).mem_sites spec)
    simpa only [Spec.fromRegions, Spec.unarySites, Spec.regionList_eq, Spec.sites] using recovered
  cases spec with
  | mk rootSort state capture regions => exact congrArg (Spec.mk rootSort state capture) same

def Operation.eval {children : Children} {fields : Fields children}
    (operation : Operation children fields) (carried : Ty → Bool)
    (regionSupported : Dialect.Region → Bool) (interpret : Interpreter children)
    (store : Dialect.Value.Store) : Option (Exact.Table (Dialect.Value operation.spec.state)) := do
  if operation.spec.supported carried regionSupported then
    let root ← store.read operation.root (.data children fields operation.spec.rootSort)
    let initial ← store.read operation.initial operation.spec.state
    let captured ← store.read operation.captures operation.spec.capture
    run operation.spec interpret captured root initial
  else none

theorem run_leaf {children : Children} {fields : Fields children} (spec : Spec children fields)
    (interpret : Interpreter children) (captured : Dialect.Value spec.capture) (sort : Nat)
    (ctor : (Children.signature children).Ctor sort)
    (leaf : (Children.signature children).arity sort ctor = 0)
    (field : Dialect.Value.FieldsValue fields sort ctor.val)
    (kids : (index : Fin ((Children.signature children).arity sort ctor)) →
      Dialect.Value
        (.data children fields ((Children.signature children).childSort sort ctor index)))
    (state : Dialect.Value spec.state) :
    run spec interpret captured (.node ctor field kids) state = some (Exact.Table.dirac state) := by
  change ((children.ctors sort).get ctor).length = 0 at leaf
  simp only [run, leaf, Nat.lt_irrefl, ↓reduceDIte]

theorem run_unary {children : Children} {fields : Fields children} (spec : Spec children fields)
    (interpret : Interpreter children) (captured : Dialect.Value spec.capture) (sort : Nat)
    (ctor : (Children.signature children).Ctor sort)
    (unary : (Children.signature children).arity sort ctor = 1)
    (field : Dialect.Value.FieldsValue fields sort ctor.val)
    (kids : (index : Fin ((Children.signature children).arity sort ctor)) →
      Dialect.Value
        (.data children fields ((Children.signature children).childSort sort ctor index)))
    (state : Dialect.Value spec.state) :
    run spec interpret captured (.node ctor field kids) state =
      (step spec interpret captured sort ctor field state).bind fun outcomes =>
        Exact.Table.Bind.bindTable? outcomes fun next =>
          run spec interpret captured (kids ⟨0, by omega⟩) next := by
  change ((children.ctors sort).get ctor).length = 1 at unary
  simp only [run, unary, Nat.zero_lt_one, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]

theorem successful_calls {α β : Type} (outcomes : Exact.Table α)
    (continuation : α → Option (Exact.Table β)) {answer : Exact.Table β}
    (successful : Exact.Table.Bind.bindTable? outcomes continuation = some answer) :
    ∃ actual : α → Exact.Table β,
      (∀ row ∈ outcomes.prune.weights, continuation row.1 = some (actual row.1)) ∧
        answer = outcomes.prune.bind actual :=
  Exact.Table.Bind.bindTable?_rows outcomes continuation successful

end RePPL.Choir.Semantics.DataChain

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
