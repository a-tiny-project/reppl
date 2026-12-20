module

public import Examples.Studies.RecursiveMemo.Normal
public import Probability.Measure.Kernel.Pi.Demand.Residual

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.Normal

open RePPL RePPL.Ch Ch.Syntax.Type
open RePPL.Ch.Carrier.Base
open RePPL.Ch.Surface.Derived.ListLaw
open Probability
open Probability.Measure.Kernel
open Probability.Measure.Kernel.Demand

def predecessor : (key : Nat) → Reader {other : Nat // other < key} (RealTy.denote base) (Masked.denote base)
  | 0 => .ret (Cache.clamp [])
  | index + 1 => .ask ⟨index, Nat.lt_succ_self index⟩ fun value => .ret (Cache.clamp [(index, value)])

theorem predecessor_sufficient (parameters : Parameter.denote base) (key : Nat)
    (table : Nat → RealTy.denote base) :
    rawBody parameters (key, (predecessor key).eval (fun other => table other.1), ()) =
      rawBody parameters (key, lowerTable WellOrder.nat id key table, ()) := by
  cases key with
  | zero =>
      have same : lowerTable WellOrder.nat id 0 table = fun _ => Sum.inl () :=
        funext fun index => lowerTable_above (Nat.not_lt_zero index) table
      rw [same]
      rfl
  | succ index =>
      let lower := (predecessor (index + 1)).eval (fun other => table other.1)
      have previous : lower index = Sum.inr (table index) := by
        simp only [lower, predecessor, Reader.eval, Cache.clamp, Cache.lookup, ↓reduceIte]
      have original : lowerTable WellOrder.nat id (index + 1) table index = Sum.inr (table index) :=
        lowerTable_below (Nat.lt_succ_self index) table
      change bodyMeaning.kernel (index + 1, lower, parameters, ()) =
        bodyMeaning.kernel (index + 1, lowerTable WellOrder.nat id (index + 1) table, parameters, ())
      rw [body_kernel, body_kernel, stepParameters_succ parameters _ index _ previous,
        stepParameters_succ parameters _ index _ original]

def demand (parameters : Parameter.denote base) :
    Runnable WellOrder.nat id (selection parameters) () :=
  Runnable.ofStandardBorel WellOrder.nat id (rawBody parameters)
    (Syntax.FirstOrder.real .all).standardBorel (selection parameters).isProbability ()
    predecessor (predecessor_sufficient parameters)

def pathReader (keys : (Ty.list .nat).denote base) :
    Reader Nat (RealTy.denote base) ((Ty.list RealTy).denote base) :=
  (Reader.tabulate (denoteDecode base .nat keys)).bind fun values => .ret (denoteEncode base RealTy values)

theorem pathReader_eval (keys : (Ty.list .nat).denote base) (table : Nat → RealTy.denote base) :
    (pathReader keys).eval table = denoteEncode base RealTy ((denoteDecode base .nat keys).map table) := by
  rw [pathReader, Reader.eval_bind, Reader.eval_tabulate]
  rfl

theorem demand_path_from (parameters : Parameter.denote base) (keys : (Ty.list .nat).denote base)
    (cache : Cache Nat (RealTy.denote base))
    (test : (Ty.list RealTy).denote base × (Nat → RealTy.denote base) → Real.ENNReal)
    (measurable : Measure.ENNRealMeasurable
      (Measure.Space.product (Syntax.FirstOrder.list (.real .all)).space
        (Measure.Space.pi fun _ : Nat => (Syntax.FirstOrder.real .all).space)) test) :
    (demand parameters).lazyJointFrom (pathReader keys) cache (fun result =>
      Measure.lintegral (Residual.residual WellOrder.nat id keyed (selection parameters) ((), result.2.clamp))
        (fun table => test (result.1, table))) =
      Measure.lintegral (Residual.residual WellOrder.nat id keyed (selection parameters) ((), cache.clamp))
        (fun table => test (denoteEncode base RealTy ((denoteDecode base .nat keys).map table), table)) := by
  have measured : Measure.MeasurableMap
      (Measure.Space.pi fun _ : Nat => (Syntax.FirstOrder.real .all).space)
      (Syntax.FirstOrder.list (.real .all)).space (fun table => (pathReader keys).eval table) := by
    simp only [pathReader_eval]
    exact Measure.MeasurableMap.comp (Syntax.FirstOrder.list_encode_measurable (.real .all))
      (Residual.readKeys_measurable (denoteDecode base .nat keys))
  have law := (demand parameters).lazy_complete_from keyed.encode keyed.injective (pathReader keys) cache
    (fun path table => test (path, table)) (fun path => measurable.comp (pair_left_measurable path))
    (measurable.comp (Measure.Space.pair_measurable measured (Measure.MeasurableMap.identity _)))
  simpa only [pathReader_eval, (demand parameters).residual_clamp keyed] using law

theorem demand_path (parameters : Parameter.denote base) (keys : (Ty.list .nat).denote base)
    (test : (Ty.list RealTy).denote base → Real.ENNReal)
    (measurable : Measure.ENNRealMeasurable (Syntax.FirstOrder.list (.real .all)).space test) :
    (demand parameters).lazy (pathReader keys) [] test =
      Measure.lintegral (pathMeaning.kernel (keys, parameters, ())) test := by
  erw [path_kernel, Measure.lintegral_map _ _ _ measurable, table_residual]
  have law := demand_path_from parameters keys [] (fun pair => test pair.1)
    (measurable.comp (Measure.Space.first_measurable _ _))
  simp only [Measure.lintegral_const, Real.ENNReal.mul_one,
    (Residual.residual_probability WellOrder.nat id keyed (selection parameters) _).univ_eq_one] at law
  exact law

end Examples.Studies.RecursiveMemo.Normal
end
