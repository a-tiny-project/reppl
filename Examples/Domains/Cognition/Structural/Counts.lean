module

public import RePPL.Ch.Surface
meta import RePPL.Ch.Surface

@[expose] public section

namespace Examples.Domains.Cognition.Structural.Counts

open RePPL.Ch

ch def dropOne (labels : Count) : Count :=
  match labels with
  | [] => []
  | _head :: tail => tail

ch def risingProduct (start : ℝ>0) (stride : ℝ>0) (steps : Count) : ℝ>0 :=
  (steps.repeat (fun (state : ℝ>0 × ℝ>0) => (state.1 + stride, state.2 * state.1))
    (start, (1 : ℝ>0))).2

ch def factorial (labels : Count) : ℝ>0 := risingProduct 1 1 labels

ch def cardinality (labels : Count) : ℝ>0 :=
  (dropOne labels).repeat (fun (size : ℝ>0) => size + 1) 1

ch def power (base : ℝ>0) (exponent : Count) : ℝ>0 :=
  exponent.repeat (fun (value : ℝ>0) => base * value) 1

ch def directedChainCount (labels : Count) : ℝ>0 := factorial labels

ch def undirectedChainCount (labels : Count) : ℝ>0 :=
  match labels with
  | [] => 1
  | _head :: tail =>
    match tail with
    | [] => 1
    | _next :: _rest => factorial labels / (2 : ℝ>0)

ch def directedRingCount (labels : Count) : ℝ>0 := factorial (dropOne labels)

ch def undirectedRingCount (labels : Count) : ℝ>0 :=
  match dropOne (dropOne labels) with
  | [] => 1
  | _head :: _rest => factorial (dropOne labels) / (2 : ℝ>0)

ch def directedHierarchyCount (labels : Count) : ℝ>0 :=
  power (cardinality labels) (dropOne labels)

ch def undirectedHierarchyCount (labels : Count) : ℝ>0 :=
  power (cardinality labels) (dropOne (dropOne labels))

ch def treeCount (labels : Count) : ℝ>0 :=
  risingProduct 1 2 (dropOne (dropOne labels))

ch def structureCounts (labels : Count) : List ℝ>0 :=
  match labels with
  | [] => []
  | _head :: _rest =>
    [1, directedChainCount labels, undirectedChainCount labels,
      directedChainCount labels, 1, directedRingCount labels, undirectedRingCount labels,
      directedHierarchyCount labels, undirectedHierarchyCount labels, treeCount labels]

end Examples.Domains.Cognition.Structural.Counts
