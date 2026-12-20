module

public import Lean.Data.Options

@[expose] public section

/-! The options a `derive` run reads. An option is registered by its
initializer, which a module runs only for an import that loads this module's
code at compile time. `RePPL.Inference.Derive` and `RePPL.Inference.Derive.Bracket` import
this module as `meta`, so every module that can run their compile-time code
registers them, with or without a `meta` import of its own. -/

set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.Options

section

register_option reppl.derive.searchHeartbeats : Nat := {
  defValue := 0
  descr := "the heartbeats, in thousands, that one `derive` run's candidates and the \
    derivations of their premises may take between them. Each candidate's own work keeps \
    its own budget as well (`reppl.derive.candidateHeartbeats`). 0 takes the request's line: \
    `reppl.derive.baseHeartbeats`, and `reppl.derive.nodeHeartbeats` for each syntax node of \
    the programs its goals name. A `request` raises its declaration's `maxHeartbeats` by its \
    line, unless `maxHeartbeats` is set, and its search takes the line. Elsewhere a run takes \
    at most half of what remains of `maxHeartbeats` when it starts. A run inside another \
    shares the outer run's budget."
}

register_option reppl.marginalize.heartbeats : Nat := {
  defValue := 400000
  descr := "the heartbeats, in thousands, a `marginalize` step takes on its own account: what \
    it uses up to this line is not charged to the declaration, so the steps after it start \
    from the budget they would have on the collapsed program. Under a `maxHeartbeats` a \
    person wrote, and at 0, the step is charged to the declaration."
}

register_option reppl.derive.baseHeartbeats : Nat := {
  defValue := 100000
  descr := "the heartbeats, in thousands, of a request's line that do not depend on its size \
    (`reppl.derive.searchHeartbeats`)."
}

register_option reppl.derive.nodeHeartbeats : Nat := {
  defValue := 1000
  descr := "the heartbeats, in thousands, that a request's line adds for each syntax node of \
    the programs its goals name (`reppl.derive.searchHeartbeats`). A node is a constructor of \
    a program as written, or a use of a named program, whose body counts once for each \
    distinct application of it. A program under a substitution counts as the program \
    and the values the substitution writes. Nothing else is evaluated: a program that a \
    function computes counts as one node."
}

register_option reppl.derive.sliceHeartbeats : Nat := {
  defValue := 0
  descr := "the first share of the search budget, in thousands of heartbeats, that each \
    candidate of a `derive` run may take with the derivations of its premises. A pass that \
    cuts a candidate at its share and answers nothing above it runs again at twice the \
    share, while the budget affords it; then a last pass keeps the first answer in rank \
    order below the cut. 0 takes a sixteenth of the run's search budget."
}

register_option reppl.derive.candidateHeartbeats : Nat := {
  defValue := 20000
  descr := "the heartbeats, in thousands, that one candidate's own work in `derive` may \
    take before it counts as timed out: unifying it with the goal, or computing a law \
    rewrite's program. Deriving its premises is not counted against it; that shares the \
    run's budget. Outside a share of the run's search budget \
    (`reppl.derive.sliceHeartbeats`), a candidate also takes at most half of what remains of \
    the enclosing limit, and 0 leaves only that half; within one, the share bounds it."
}

end

namespace Production

register_option reppl.derive.production : Bool := {
  defValue := false
  descr := "refuse an answer of `derive` or `apply_rule` whose record names a rule, template or \
    proof declared outside the library, in an example or a test; a kept interpretation \
    passes when the run that kept it held this option and passed the check"
}

end Production

register_option reppl.exact.rowBound : Nat := {
  defValue := 4096
  descr := "the most rows an exact block may enumerate for `derive` to offer it at a \
    program. The rows are counted from the program as written before any table is built: \
    the product, over its draws, of each draw's rows. A program above the bound is left to \
    the other candidates. The kernel check of an offered block costs the size of its table."
}

register_option reppl.derive.boundary : Bool := {
  defValue := false
  descr := "hold each `derive` answer to its goal's boundary. An answer that identifies two \
    variables its goal left open, so that fixing one fixes the other, is an engine fault \
    naming them. A run whose answer stood after a preferred candidate ran out of its budget, \
    or was cut at its share, is refused rather than kept, and the refusal names the goals."
}

end RePPL.Inference.Core.Tactic.Options
