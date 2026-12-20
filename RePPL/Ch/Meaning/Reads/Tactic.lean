module

public import RePPL.Ch.Meaning.Reads
public import RePPL.Ch.Meaning.Reads.Apply
public import RePPL.Ch.Meaning.Reads.Code
public import RePPL.Ch.Meaning.Reads.Data
public import RePPL.Ch.Meaning.Reads.List
public import RePPL.Ch.Meaning.Reads.Values

/-!
# Reading a phrase by its constructs

`reads` proves `Reads phrase region ?reading` by the rule of each construct of
the phrase, and so finds the reading. The reading must be left for it to
assign: open `∃ reading, Reads phrase region reading` with `constructor` or
`apply Exists.intro`, or write `⟨_, by reads⟩` as a term. A reading named
by `?_` in `refine` cannot be assigned. A part with a hypothesis that reads it
is read by the hypothesis, and a part with neither a rule here nor a
hypothesis is left as a goal. The rules of derived constructs (lists, the
total normalizer) come first: such a construct unfolds to an application, and
would otherwise be read as one.

It takes no rule with a side condition: a call (`Reads.call`), a promotion
(`Reads.promote`), and a change of region or context (`Reads.restrict`,
`Reads.subst`, `Reads.rename`) are given by hand. A renamed part that is
safe everywhere is given by `Reads.rename_of_safe`, whose reading rewrites.
`read_point` simplifies a value's reading at a point through its
conditionals. It splits each conditional at its condition before it
simplifies the point, since a simplified point no longer fits the
condition's decision; it then reads each condition as a Boolean and the
point's environment through the region maps. The branches are left as goals,
with each condition as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning

/-- Read a phrase by the rule of each of its constructs. -/
macro "reads" : tactic => `(tactic| repeat' first
  | (show RePPL.Ch.Meaning.Reads _ _ _; assumption)
  | apply RePPL.Ch.Meaning.Reads.listNil
  | apply RePPL.Ch.Meaning.Reads.listCons
  | apply RePPL.Ch.Meaning.Reads.listFold
  | apply RePPL.Ch.Meaning.Reads.listView
  | apply RePPL.Ch.Meaning.Reads.normalizeTotal
  | apply RePPL.Ch.Meaning.Reads.var
  | apply RePPL.Ch.Meaning.Reads.unit
  | apply RePPL.Ch.Meaning.Reads.nat
  | apply RePPL.Ch.Meaning.Reads.bool
  | apply RePPL.Ch.Meaning.Reads.atom
  | apply RePPL.Ch.Meaning.Reads.literal
  | apply RePPL.Ch.Meaning.Reads.nullary
  | apply RePPL.Ch.Meaning.Reads.unary
  | apply RePPL.Ch.Meaning.Reads.binary
  | apply RePPL.Ch.Meaning.Reads.pair
  | apply RePPL.Ch.Meaning.Reads.projectFirst
  | apply RePPL.Ch.Meaning.Reads.projectSecond
  | apply RePPL.Ch.Meaning.Reads.inl
  | apply RePPL.Ch.Meaning.Reads.inr
  | apply RePPL.Ch.Meaning.Reads.ite
  | apply RePPL.Ch.Meaning.Reads.valueSumCases
  | apply RePPL.Ch.Meaning.Reads.atomEq
  | apply RePPL.Ch.Meaning.Reads.indexEq
  | apply RePPL.Ch.Meaning.Reads.indexArith
  | apply RePPL.Ch.Meaning.Reads.reduce
  | apply RePPL.Ch.Meaning.Reads.tensorIndex
  | apply RePPL.Ch.Meaning.Reads.tabulate
  | apply RePPL.Ch.Meaning.Reads.lam
  | apply RePPL.Ch.Meaning.Reads.app
  | apply RePPL.Ch.Meaning.Reads.thunk
  | apply RePPL.Ch.Meaning.Reads.force
  | apply RePPL.Ch.Meaning.Reads.argsNil
  | apply RePPL.Ch.Meaning.Reads.argsCons
  | apply RePPL.Ch.Meaning.Reads.roll
  | apply RePPL.Ch.Meaning.Reads.unroll
  | apply RePPL.Ch.Meaning.Reads.fold
  | apply RePPL.Ch.Meaning.Reads.ret
  | apply RePPL.Ch.Meaning.Reads.lift
  | apply RePPL.Ch.Meaning.Reads.bind
  | apply RePPL.Ch.Meaning.Reads.score
  | apply RePPL.Ch.Meaning.Reads.prim
  | apply RePPL.Ch.Meaning.Reads.sumCases
  | apply RePPL.Ch.Meaning.Reads.vmap
  | apply RePPL.Ch.Meaning.Reads.require
  | apply RePPL.Ch.Meaning.Reads.fail
  | apply RePPL.Ch.Meaning.Reads.superpose
  | apply RePPL.Ch.Meaning.Reads.mem
  | apply RePPL.Ch.Meaning.Reads.foldM)

/-- Simplify a value's reading at a point, splitting its conditionals. -/
macro "read_point" : tactic => `(tactic| (
  try simp only [Probability.QuasiBorel.Space.curry_apply, Probability.QuasiBorel.Hom.comp_apply]
  repeat' (rw [RePPL.Ch.Meaning.Safe.Region.holds_apply]; split)
  all_goals (try rw [RePPL.Ch.Meaning.Safe.Region.holds_iff] at *)
  all_goals (try simp only [Probability.QuasiBorel.Hom.comp_apply,
    Probability.QuasiBorel.Space.pair_apply, Probability.QuasiBorel.Hom.constant_apply,
    Probability.QuasiBorel.Space.subtypeVal_ambient, Probability.QuasiBorel.Space.swap_apply,
    Probability.QuasiBorel.Space.curry_apply,
    RePPL.Ch.Meaning.Safe.Region.ambient_truePoint,
    RePPL.Ch.Meaning.Safe.Region.ambient_falsePoint,
    RePPL.Ch.Meaning.Safe.Region.ambient_everywhere,
    RePPL.Ch.Meaning.Safe.Region.ambient_extendMap,
    RePPL.Ch.Meaning.Safe.Region.ambient_restrictMap,
    RePPL.Ch.Meaning.Space.Types.lookup_head, RePPL.Ch.Meaning.Space.Types.lookup_tail,
    RePPL.Ch.Meaning.FirstOrder.Values.lookup_ofAtomicEnvironment,
    RePPL.Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom_fst,
    RePPL.Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom_snd,
    RePPL.Ch.Meaning.Space.Comparison.ofAtomic_nat,
    RePPL.Ch.Meaning.Space.Operations.binaryValue_natLt,
    RePPL.Ch.Meaning.Space.Operations.binaryValue_natEq,
    RePPL.Ch.Meaning.Space.Operations.binaryValue_natAdd,
    RePPL.Ch.Meaning.Space.Operations.binaryValue_natSub,
    RePPL.Ch.Meaning.Space.Operations.binaryValue_natMul,
    RePPL.Ch.Meaning.Space.Operations.binaryValue_natDiv,
    RePPL.Ch.Meaning.Space.Operations.binaryValue_natMod,
    RePPL.Ch.Meaning.Safe.List.consValue_pair,
    RePPL.Ch.Meaning.FirstOrder.List.decode_encode] at *)))

end RePPL.Ch.Meaning
