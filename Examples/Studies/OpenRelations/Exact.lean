module

public import Examples.Studies.OpenRelations.Corpus
public import Examples.Studies.OpenRelations.Path
public import Examples.Studies.OpenRelations.Stopping

public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations

def describe (c : Corpus) (program : Program) : String :=
  String.intercalate " " (program.map fun h =>
    c.labels[h.rel]! ++ if h.backward then "⁻¹" else "")

structure Prediction where
  evidence : Rat
  answers : List (String × Rat)
  visited : Nat
  deriving Repr

def Prediction.probability (p : Prediction) (name : String) : Rat :=
  (p.answers.lookup name).getD 0

structure Explanation extends Prediction where
  programs : List (Program × Rat)
  deriving Repr

def Explanation.posterior (p : Explanation) (path : Program) : Rat :=
  (p.programs.lookup path).getD 0

structure Reading where
  program : Program
  probability : Rat
  classMass : Rat
  deriving Repr

structure LengthPosterior extends Prediction where
  lengths : List Rat
  tail : Rat
  mean : Rat
  deriving Repr

structure Discovery extends LengthPosterior where
  readings : List Reading
  deriving Repr

structure BytePrediction where
  evidence : Rat
  outcomes : List (Option UInt8 × Rat)
  deriving Repr

def Prediction.nextByte (prediction : Prediction) (seen : List UInt8) : Option BytePrediction := do
  let mut mass : Std.HashMap (Option UInt8) Rat := {}
  let mut z : Rat := 0
  for (name, p) in prediction.answers do
    let word := (name ++ "\n").toUTF8.data.toList
    if seen.isPrefixOf word then
      z := z + p
      mass := mass.alter word[seen.length]? fun v => some (v.getD 0 + p)
  guard (z != 0)
  return ⟨prediction.evidence * z, mass.toList.map fun (byte, w) => (byte, w / z)⟩

namespace Exact

private def worlds (s : Scene) : List Graph :=
  s.reports.foldr (fun r gs =>
    let targets := if r.left == r.right then [r.left] else [r.left, r.right]
    targets.flatMap fun y => gs.map fun g => ⟨r.src, r.rel, y⟩ :: g) [[]]

private structure Block where
  scene : Scene
  graphs : List Graph
  alphabet : Nat

private def blocks (c : Corpus) : List (List Block) := Id.run do
  let mut seen := 0
  let mut result := [[]]
  for s in c.scenes do
    for r in s.reports do seen := max seen (r.rel + 1)
    if s.prompts.isEmpty then continue
    let gs := worlds s
    let shared := (s.prompts.map (·.word)).eraseDups.length > 1
    let choices := if shared then gs.map (fun g => [g]) else [gs]
    result := result.flatMap fun bs => choices.map fun choice => ⟨s, choice, seen⟩ :: bs
  return result.map List.reverse

private structure Use where
  src : Nat
  pool : List Nat
  answer : Option Nat

private structure Context where
  graphs : List Graph
  uses : List Use

private def contexts (blocks : List Block) (word : Nat) : Nat × List Context := Id.run do
  let mut k := 0
  let mut contexts := []
  for b in blocks do
    let qs := b.scene.prompts.filter (·.word == word)
    if qs.isEmpty then continue
    if k == 0 then k := b.alphabet
    let uses := qs.map fun q => Use.mk q.src (b.scene.pool q.src) q.answer
    contexts := ⟨b.graphs, uses⟩ :: contexts
  return (k, contexts.reverse)

private abbrev Reach := List (List (List Nat))

private def initial (cs : List Context) : Reach :=
  cs.map fun c => c.graphs.map fun _ => c.uses.map fun q => 1 <<< q.src

private def advance (cs : List Context) (state : Reach) (step : Step) : Reach :=
  List.zipWith (fun c worlds =>
    List.zipWith (fun g masks => masks.map (follow g step)) c.graphs worlds) cs state

private structure Mass where
  evidence : Rat
  answers : List Rat := []
  deriving Inhabited, BEq, Hashable

private def Mass.scale (x : Mass) (w : Rat) : Mass :=
  ⟨w * x.evidence, x.answers.map (w * ·)⟩

private def Mass.add (x y : Mass) : Mass :=
  ⟨x.evidence + y.evidence, if x.answers.isEmpty then y.answers
    else if y.answers.isEmpty then x.answers else List.zipWith (· + ·) x.answers y.answers⟩

private def Mass.combine (x y : Mass) : Mass :=
  if x.answers.isEmpty then y.scale x.evidence else x.scale y.evidence

private def likelihood (queries : List Use) (masks : List Nat) : Mass := Id.run do
  let mut w : Rat := 1
  let mut prediction := []
  for q in queries, mask in masks do
    let hits := q.pool.countP (mask.testBit ·)
    let uniform : Rat := 1 / q.pool.length
    let prob := fun y =>
      if hits == 0 then uniform
      else uniform / 8 + if mask.testBit y then 7 / (8 * (hits : Rat)) else 0
    match q.answer with
    | some y => w := w * prob y
    | none => prediction := q.pool.map prob
  return (Mass.mk 1 prediction).scale w

private def evaluate (cs : List Context) (state : Reach) : Mass := Id.run do
  let mut result : Mass := {evidence := 1}
  for c in cs, variants in state do
    let sum := variants.foldl (fun acc masks => acc.add (likelihood c.uses masks))
      (Mass.mk 0 [])
    result := result.combine (sum.scale (1 / (variants.length : Rat)))
  return result

private structure Problem where
  cs : List Context
  alphabet : List Step
  score : Reach → Mass

private def problem (branches : List (List Block × Rat)) (w : Nat) : Problem :=
  let groups := branches.map fun (bs, p) => (contexts bs w, p)
  let k := (groups.head?.map (·.1.1)).getD 0
  let alphabet := (List.range k).flatMap fun r => [Step.mk r false, Step.mk r true]
  let cs := groups.flatMap (·.1.2)
  let score := fun (state : Reach) => Id.run do
    let mut rest := state
    let mut total := Mass.mk 0 []
    for ((_, group), weight) in groups do
      let (part, remaining) := rest.splitAt group.length
      total := total.add ((evaluate group part).scale weight)
      rest := remaining
    return total
  ⟨cs, alphabet, score⟩

private def condition {m : Type → Type} [Monad m] (c : Corpus)
    (evidence : Problem → m (Rat × Nat)) : m (Problem × Nat) := do
  let branches := blocks c
  let mut weights := []
  let mut visited := 0
  for bs in branches do
    let mut weight : Rat := 1 / (branches.length : Rat)
    for w in [:c.words.size] do
      if w == c.question.word then continue
      let (z, count) ← evidence (problem [(bs, 1)] w)
      weight := weight * z
      visited := visited + count
    weights := (bs, weight) :: weights
  return (problem weights c.question.word, visited)

private def prediction (c : Corpus) (sum : Mass) (visited : Nat) : Prediction :=
  let names := List.zipWith (fun i w => (c.names[i]!, w / sum.evidence)) c.candidates sum.answers
  ⟨sum.evidence, names, visited⟩

private structure Class where
  reach : Reach
  count : Nat
  path : Program

private def expand (cs : List Context) (alphabet : List Step) (frontier : List Class)
    (merge : Bool) : List Class := Id.run do
  let mut counts : Std.HashMap Reach Nat := {}
  let mut results := []
  for item in frontier do
    for h in alphabet do
      let next := advance cs item.reach h
      if merge then
        counts := counts.alter next fun old => some (old.getD 0 + item.count)
      else
        results := Class.mk next 1 (h :: item.path) :: results
  if merge then
    return counts.fold (fun acc key n => Class.mk key n [] :: acc) []
  return results

private structure Marginal where
  mass : Mass
  paths : List (Program × Rat)
  visited : Nat

private def marginal (p : Problem) (extra : Nat) (merge : Bool) : Marginal := Id.run do
  let mut frontier := [Class.mk (initial p.cs) 1 []]
  let mut prior : Rat := 1
  let mut sum := Mass.mk 0 []
  let mut paths := []
  let mut visited := 0
  for depth in [:extra + 1] do
    frontier := expand p.cs p.alphabet frontier merge
    visited := visited + frontier.length
    prior := prior / p.alphabet.length
    if depth < extra then prior := prior / 2
    for item in frontier do
      let mass := (p.score item.reach).scale (prior * item.count)
      sum := sum.add mass
      unless merge do paths := (item.path.reverse, mass.evidence) :: paths
  return ⟨sum, paths, visited⟩

private def solve (c : Corpus) (extra : Nat) (merge : Bool) : Explanation := Id.run do
  let (problem, count) ← condition (m := Id) c fun p => do
    let result := marginal p extra merge
    return (result.mass.evidence, result.visited)
  let result := marginal problem extra merge
  let programs := result.paths.map fun (path, w) => (path, w / result.mass.evidence)
  return ⟨prediction c result.mass (count + result.visited), programs⟩

def predict (c : Corpus) (extra : Nat) : Prediction :=
  (solve c extra true).toPrediction

def explain (c : Corpus) (extra : Nat) : Explanation :=
  solve c extra false

private structure Automaton where
  states : Array (Reach × Program)
  chain : Chain

private def automaton (p : Problem) : Automaton :=
  let bits := p.cs.foldl (fun n c =>
    n + c.graphs.length * (c.uses.map (fun q => q.pool.length + 1)).sum) 0
  let step := fun ((reach, path) : Reach × Program) =>
    p.alphabet.toArray.map fun h => ((advance p.cs reach h, h :: path), 1)
  let (chain, states) := Chain.closure (2 ^ bits) Prod.fst (step (initial p.cs, [])) step
  ⟨states, chain⟩

private structure Signal where
  chain : Chain
  scores : Array Mass
  deriving BEq, Inhabited

private def signal (p : Problem) (g : Automaton) : Signal :=
  ⟨g.chain, g.states.map fun (reach, _) => p.score reach⟩

private def Signal.lump (s : Signal) : Signal :=
  let (chain, scores) := s.chain.lump s.scores
  ⟨chain, scores⟩

private def Signal.together (s t : Signal) : Signal :=
  let (chain, pairs) := s.chain.together t.chain
  ⟨chain, pairs.map fun (i, j) => s.scores[i]!.combine t.scores[j]!⟩

private structure Summary extends Signal where
  probabilities : Chain.Distribution
  total : Mass

private def Signal.summarize (s : Signal) (extra : Option Nat := none) : Except String Summary := do
  let probabilities ← match extra with
    | none => s.chain.distribution
    | some n => pure (s.chain.capped n)
  let mut total := Mass.mk 0 []
  for score in s.scores, mass in probabilities.mass do
    total := total.add (score.scale mass)
  unless total.evidence > 0 do throw "The observations have zero evidence"
  return ⟨s, probabilities, total⟩

private def expectation (scores : Array Mass) (weights : Array Rat) : Rat :=
  (Array.zipWith (fun s w => s.evidence * w) scores weights).toList.sum

private def posterior (c : Corpus) (terms : List (Rat × Summary)) (visited through : Nat)
    (extra : Option Nat := none) : LengthPosterior := Id.run do
  let mut total := Mass.mk 0 []
  let mut moment := 0
  let mut layers := []
  for (w, s) in terms do
    total := total.add (s.total.scale w)
    moment := moment + w * expectation s.scores s.probabilities.moment
    layers := (s, s.chain.start.map (w * ·)) :: layers
  let weight := fun (layer : List (Summary × Array Rat)) =>
    (layer.map fun (s, v) => expectation s.scores v).sum
  let z := total.evidence
  let mut remaining := z
  let mut best := weight layers
  let mut lengths := []
  let count := extra.map (· + 1) |>.getD (max through (best.den.log2 + 1))
  for i in [:count] do
    let w := if extra == some i then 2 * weight layers else weight layers
    lengths := w / z :: lengths
    remaining := remaining - w
    best := max best w
    if extra.isNone && through ≤ i + 1 && remaining < best then break
    layers := layers.map fun (s, v) => (s, s.chain.advance v)
  return ⟨prediction c total visited, lengths.reverse, remaining / z, moment / z⟩

def discover (c : Corpus) (through := 6) : Except String Discovery := do
  let (p, count) ← condition c fun other => do
    let g := automaton other
    let s ← (signal other g).lump.summarize
    return (s.total.evidence, g.states.size)
  let g := automaton p
  let s ← (signal p g).summarize
  let z := s.total.evidence
  let mut readings := []
  for (_, path) in g.states, score in s.scores, mass in s.probabilities.mass do
    let prior : Rat := 1 / (2 * (p.alphabet.length : Rat)) ^ path.length
    readings := Reading.mk path.reverse (score.evidence * prior / z)
      (score.evidence * mass / z) :: readings
  let result := posterior c [(1, s)] (count + g.states.size) through
  return ⟨result, readings.mergeSort (fun a b => a.probability ≥ b.probability)⟩

private def companions (ws : List Nat) : List ((List Nat × List Nat) × Rat) := Id.run do
  let mut parts : Std.HashMap (List Nat × List Nat) Rat := {}
  parts := parts.insert ([], []) 1
  for w in ws.reverse do
    let mut next : Std.HashMap (List Nat × List Nat) Rat := {}
    for ((peers, rest), p) in parts do
      let joined := p * (peers.length + 1 : Rat) / (peers.length + rest.length + 2 : Rat)
      next := next.alter (w :: peers, rest) fun old => some (old.getD 0 + joined)
      next := next.alter (peers, w :: rest) fun old => some (old.getD 0 + (p - joined))
    parts := next
  return parts.toList

private def sharedSignal (words : Array Signal) (group : List Nat) : Except String Signal := do
  let signals := group.map (words[·]!)
  let first :: rest := signals.mergeSort (fun a b => a.scores.size ≤ b.scores.size)
    | throw "Empty group of words"
  return rest.foldl (fun joint s => joint.lump.together s) first

def pooled (c : Corpus) (through := 6) (extra : Option Nat := none) :
    Except String LengthPosterior := do
  let branches := blocks c
  let mut terms := []
  let mut visited := 0
  for bs in branches do
    let words := Array.ofFn fun w : Fin c.words.size =>
      let p := problem [(bs, 1)] w.val
      (signal p (automaton p)).lump
    let query := c.question.word
    let others := ((List.range words.size).erase query).map fun w => words.idxOf words[w]!
    let parts := (companions others.mergeSort).mergeSort fun a b => a.1.1.length ≤ b.1.1.length
    let mut together : Std.HashMap (List Nat) Rat := {}
    let mut evidence : Std.HashMap (List Nat) Rat := {}
    evidence := evidence.insert [] 1
    for ((members, _), _) in parts do
      let w :: tail := members | continue
      let s ← (← sharedSignal words members).summarize extra
      visited := visited + s.scores.size
      together := together.insert members s.total.evidence
      let mut z := 0
      for ((peers, rest), p) in companions tail do
        z := z + p * together[w :: peers]! * evidence[rest]!
      evidence := evidence.insert members z
    for ((peers, rest), p) in parts do
      let s ← (← sharedSignal words (query :: peers)).summarize extra
      visited := visited + s.scores.size
      terms := (p * evidence[rest]! / branches.length, s) :: terms
  return posterior c terms visited through extra

end Exact

end Examples.Studies.OpenRelations
