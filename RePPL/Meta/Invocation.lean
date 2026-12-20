module

public import Lean.CoreM
public import Std.Sync.Mutex
public meta import Std.Sync.Mutex

public section

set_option autoImplicit false

namespace RePPL.Meta.Invocation

open Lean

private structure Registry where
  next : Nat := 0
  cleanups : Std.HashMap Nat (Array (BaseIO Unit)) := {}
  deriving Inhabited

private initialize registry : Std.Mutex Registry ← Std.Mutex.new {}

private def optionKey : Name := `reppl.invocation.run

/-- One value for each run in progress. A value is reachable from a reference
the whole process shares, so the runtime counts it shared for as long as it
lives: an update of an array or a `Std.HashMap` beneath it copies the whole
structure, and never happens in place. Keep what grows through a run in a
persistent structure, as `Lean.PersistentHashMap`, whose update copies one
path. -/
structure Cache (α : Type) where
  private values : IO.Ref (Std.HashMap Nat α)
  deriving Nonempty

def Cache.new {α : Type} : BaseIO (Cache α) :=
  return { values := ← IO.mkRef {} }

def currentId? : CoreM (Option Nat) := do
  let some key := (← getOptions).get? (α := Nat) optionKey | return none
  registry.atomically do
    return if (← get).cleanups.contains key then some key else none

def Cache.current {α : Type} (cache : Cache α) (init : BaseIO α) : CoreM α := do
  let key : Option Nat := (← getOptions).get? optionKey
  registry.atomically do
    let some key := key | return ← init
    let some cleanups := (← get).cleanups[key]? | return ← init
    if let some known := (← cache.values.get)[key]? then return known
    let value ← init
    let cleanup := cache.values.modify (·.erase key)
    modify fun state => { state with cleanups := state.cleanups.insert key (cleanups.push cleanup) }
    cache.values.modify (·.insert key value)
    return value

private def start : BaseIO Nat := registry.atomically do
  let key := (← get).next
  modify fun state => { state with next := key + 1, cleanups := state.cleanups.insert key #[] }
  return key

private def finish (key : Nat) : BaseIO Unit := registry.atomically do
  let cleanups := ((← get).cleanups[key]?).getD #[]
  modify fun state => { state with cleanups := state.cleanups.erase key }
  for cleanup in cleanups do cleanup

def withRun {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadControlT CoreM m] [MonadFinally m] (action : m α) : m α := do
  let key ← (start : BaseIO _)
  try
    mapCoreM (fun action => withReader (fun context =>
      { context with options := context.options.insert optionKey (.ofNat key) }) action) action
  finally
    (finish key : BaseIO _)

def withinRun {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadLiftT CoreM m] [MonadControlT CoreM m] [MonadFinally m] (action : m α) : m α := do
  if (← (currentId? : CoreM _)).isSome then action else withRun action

end RePPL.Meta.Invocation
