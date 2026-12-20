module

public import Probability.Measure.Kernel.Pi.Demand.Law
public import Probability.Measure.Kernel.Pi.Recursive
public import Probability.Measure.Kernel.Randomization.Congruence

set_option autoImplicit false

namespace Probability.Measure.Kernel.Demand
public section


open Probability.Real Probability.Measure.Real

universe a b c d e

variable {Input : Type a} {Key : Type b} {Value : Type c} {Rank : Type d} {Answer : Type e}
  {source : Space Input} {keySpace : Space Key} {target : Space Value}

structure Runnable (order : WellOrder Rank) (rank : Key → Rank)
    {body : Kernel (RecSource keySpace source target) target} (selection : Randomizer body)
    (input : Input) where
  reader : (key : Key) → Reader {other : Key // order.lt (rank other) (rank key)} Value (UnitInterval → Value)
  realizes : ∀ key table seed,
    (reader key).eval (fun other => table other.1) seed =
      selection.function ((key, lowerTable order rank (rank key) table, input), seed)

namespace Runnable

variable {order : WellOrder Rank} {rank : Key → Rank}
  {body : Kernel (RecSource keySpace source target) target}
  {selection : Randomizer body} {input : Input}

@[expose] noncomputable def ofStandardBorel (order : WellOrder Rank) (rank : Key → Rank)
    (body : Kernel (RecSource keySpace source target) target) (presentation : StandardBorel target)
    (normalized : ∀ point, Measure.IsProbability (body point)) (input : Input)
    (view : (key : Key) → Reader {other : Key // order.lt (rank other) (rank key)} Value (Masked Key Value))
    (sufficient : ∀ key table, body (key, (view key).eval (fun other => table other.1), input) =
      body (key, lowerTable order rank (rank key) table, input)) :
    Runnable order rank (Randomizer.ofStandardBorel body presentation normalized) input where
  reader key := (view key).bind fun lower => .ret fun seed =>
    (Randomizer.ofStandardBorel body presentation normalized).function ((key, lower, input), seed)
  realizes key table seed := by
    rw [Reader.eval_bind, Reader.eval]
    exact Randomizer.ofStandardBorel_congr body presentation normalized (sufficient key table) seed

@[expose] noncomputable def lazyJointFrom [DecidableEq Key] (runnable : Runnable order rank selection input)
    (client : Reader Key Value Answer) (cache : Cache Key Value)
    (test : (Answer × Cache Key Value) → ENNReal) : ENNReal :=
  (clientProgram (fun first second => order.lt (rank first) (rank second))
    (InvImage.wf rank order.wf) runnable.reader client cache).expect (fun _ => uniform01) test

@[expose] noncomputable def lazy [DecidableEq Key] (runnable : Runnable order rank selection input)
    (client : Reader Key Value Answer) (cache : Cache Key Value) (test : Answer → ENNReal) : ENNReal :=
  runnable.lazyJointFrom client cache (fun result => test result.1)

@[expose] noncomputable def lazyJoint [DecidableEq Key] (runnable : Runnable order rank selection input)
    (client : Reader Key Value Answer) (test : (Answer × Cache Key Value) → ENNReal) : ENNReal :=
  runnable.lazyJointFrom client [] test

@[expose] noncomputable def completion [DecidableEq Key] (runnable : Runnable order rank selection input)
    (cache : Cache Key Value) (seeds : Key → UnitInterval) : Key → Value :=
  complete (fun first second => order.lt (rank first) (rank second))
    (InvImage.wf rank order.wf) runnable.reader cache seeds

theorem completion_measurable [DecidableEq Key] (runnable : Runnable order rank selection input)
    (cache : Cache Key Value) :
    MeasurableMap (Space.pi fun _ : Key => unitBorel) (Space.pi fun _ : Key => target)
      (runnable.completion cache) := by
  apply Space.pi_measurable
  intro key
  induction key using (InvImage.wf rank order.wf).induction with
  | h key ih =>
      cases found : cache.lookup key with
      | some value =>
          have same : (fun seeds => runnable.completion cache seeds key) = (fun _ => value) := by
            funext seeds
            exact (complete_eq _ _ _ _ _ key).trans (by rw [found])
          rw [same]
          intro event eventMeasurable
          exact MeasurableMap.constant (Space.pi fun _ : Key => unitBorel) target value eventMeasurable
      | none =>
          have same : (fun seeds => runnable.completion cache seeds key) =
              (fun seeds => selection.function
                ((key, lowerTable order rank (rank key) (runnable.completion cache seeds), input), seeds key)) := by
            funext seeds
            rw [completion, complete_eq, found]
            exact runnable.realizes key _ _
          rw [same]
          apply MeasurableMap.comp selection.measurable
          apply Space.pair_measurable
          · exact Space.pair_measurable (MeasurableMap.constant _ _ key)
              (Space.pair_measurable (lowerTable_comp_measurable order rank (rank key)
                (fun other below => ih other below)) (MeasurableMap.constant _ _ input))
          · exact Space.coordinate_measurable (fun _ : Key => unitBorel) key

@[expose] noncomputable def residual [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (cache : Cache Key Value) : Measure (Space.pi fun _ : Key => target) :=
  Memo.uniformSequence.map (fun seeds => runnable.completion cache (fun key => seeds (encode key)))
    (MeasurableMap.comp (runnable.completion_measurable cache)
      (Space.pi_reindex (fun _ : Nat => unitBorel) encode))

theorem residual_probability [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (cache : Cache Key Value) : (runnable.residual encode cache).IsProbability := by
  unfold residual
  exact Memo.uniformSequence_probability.map _
    (MeasurableMap.comp (runnable.completion_measurable cache)
      (Space.pi_reindex (fun _ : Nat => unitBorel) encode))

theorem completion_empty [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (seeds : Nat → UnitInterval) :
    runnable.completion [] (fun key => seeds (encode key)) =
      recTable order rank encode selection (input, seeds) := by
  have unfolding : ∀ key, recTable order rank encode selection (input, seeds) key =
      (runnable.reader key).eval
        (fun other => recTable order rank encode selection (input, seeds) other.1) (seeds (encode key)) :=
    fun key => (recTable_unfold order rank encode selection (input, seeds) key).trans
      (runnable.realizes key _ _).symm
  exact complete_reference _ _ _ _ _ _ (fun _ _ member => nomatch member) unfolding

theorem residual_empty [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) :
    runnable.residual encode [] = piRec order rank encode selection input := by
  rw [residual, piRec_apply]
  congr 1
  exact funext (runnable.completion_empty encode)

theorem seeded_correct [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (seeds : Nat → UnitInterval) (client : Reader Key Value Answer) :
    (((clientProgram (fun first second => order.lt (rank first) (rank second))
      (InvImage.wf rank order.wf) runnable.reader client []).rekey encode).eval seeds).1 =
        client.eval (recTable order rank encode selection (input, seeds)) := by
  rw [Reader.eval_rekey, clientProgram_eval]
  exact (run_complete _ (InvImage.wf rank order.wf) runnable.reader _ client []).1.trans
    (congrArg client.eval (runnable.completion_empty encode seeds))

theorem completion_run [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (seeds : Nat → UnitInterval) (client : Reader Key Value Answer) :
    runnable.completion
        (run (fun first second => order.lt (rank first) (rank second))
          (InvImage.wf rank order.wf) runnable.reader (fun key => seeds (encode key)) client []).2
        (fun key => seeds (encode key)) =
      recTable order rank encode selection (input, seeds) := by
  exact (run_complete _ (InvImage.wf rank order.wf) runnable.reader _ client []).2.1.trans
    (runnable.completion_empty encode seeds)

theorem lazy_residual_from [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    (client : Reader Key Value Answer) (cache : Cache Key Value)
    (test : (Answer × Cache Key Value) → (Key → Value) → ENNReal)
    (testMeasurable : ∀ result, ENNRealMeasurable (Space.pi fun _ : Key => target) (test result))
    (jointMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => unitBorel) (fun seeds =>
      test (run (fun first second => order.lt (rank first) (rank second))
        (InvImage.wf rank order.wf) runnable.reader (fun key => seeds (encode key)) client cache)
        (runnable.completion cache (fun key => seeds (encode key))))) :
    runnable.lazyJointFrom client cache (fun result => lintegral (runnable.residual encode result.2) (test result)) =
      lintegral Memo.uniformSequence (fun seeds =>
        test (run (fun first second => order.lt (rank first) (rank second))
          (InvImage.wf rank order.wf) runnable.reader (fun key => seeds (encode key)) client cache)
          (runnable.completion cache (fun key => seeds (encode key)))) := by
  let raw := clientProgram (fun first second => order.lt (rank first) (rank second))
    (InvImage.wf rank order.wf) runnable.reader client cache
  let code := raw.rekey encode
  let finish : (Answer × Cache Key Value) → (Nat → UnitInterval) → ENNReal := fun result seeds =>
    test result (runnable.completion result.2 (fun key => seeds (encode key)))
  have traced : code.Trace (cache.keys.map encode) (fun result keys => keys = result.2.keys.map encode) := by
    have h := Reader.trace_rekey encode injective raw cache.keys _
      (clientProgram_trace (fun first second => order.lt (rank first) (rank second))
        (InvImage.wf rank order.wf) (fun {first second third} h h' => order.trans h h')
        runnable.reader client cache)
    exact Reader.trace_mono _ _ _ _ (fun result keys ⟨original, same, good⟩ => by rw [same, ← good]) h
  have hidden : ∀ result keys, keys = result.2.keys.map encode → ∀ key ∈ keys, ∀ seeds value,
      finish result (Probability.Measure.Pi.replace seeds key value) = finish result seeds := by
    intro result keys good key member seeds value
    rw [good] at member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    apply congrArg (test result)
    apply complete_congr_seeds
    intro other missing
    apply Probability.Measure.Pi.replace_other
    intro same
    have equal := injective same
    exact (Cache.lookup_none result.2 other).mp missing (equal.symm ▸ present)
  have diagonal : (fun seeds => finish (code.eval seeds) seeds) =
      (fun seeds => test (run (fun first second => order.lt (rank first) (rank second))
        (InvImage.wf rank order.wf) runnable.reader (fun key => seeds (encode key)) client cache)
        (runnable.completion cache (fun key => seeds (encode key)))) := by
    funext seeds
    dsimp only [finish, code, raw]
    rw [Reader.eval_rekey, clientProgram_eval]
    exact congrArg (test _) (run_complete _ (InvImage.wf rank order.wf) runnable.reader _ client cache).2.1
  have measured : ENNRealMeasurable (Space.pi fun _ : Nat => unitBorel)
      (fun seeds => finish (code.eval seeds) seeds) := by
    rw [diagonal]
    exact jointMeasurable
  have deferred := Reader.expect_residual Memo.uniformSequence_isProduct code _ _ traced finish hidden measured
  rw [diagonal] at deferred
  have integrals : (fun result => lintegral Memo.uniformSequence (finish result)) =
      (fun result => lintegral (runnable.residual encode result.2) (test result)) := by
    funext result
    unfold residual
    exact (lintegral_map Memo.uniformSequence _
      (MeasurableMap.comp (runnable.completion_measurable result.2)
        (Space.pi_reindex (fun _ : Nat => unitBorel) encode)) (testMeasurable result)).symm
  rw [integrals] at deferred
  exact (Reader.expect_rekey (fun _ => uniform01) encode raw
    (fun result => lintegral (runnable.residual encode result.2) (test result))).symm.trans deferred

theorem lazy_residual [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    (client : Reader Key Value Answer)
    (test : (Answer × Cache Key Value) → (Key → Value) → ENNReal)
    (testMeasurable : ∀ result, ENNRealMeasurable (Space.pi fun _ : Key => target) (test result))
    (jointMeasurable : ENNRealMeasurable (Space.pi fun _ : Nat => unitBorel) (fun seeds =>
      test (run (fun first second => order.lt (rank first) (rank second))
        (InvImage.wf rank order.wf) runnable.reader (fun key => seeds (encode key)) client [])
        (recTable order rank encode selection (input, seeds)))) :
    runnable.lazyJoint client (fun result => lintegral (runnable.residual encode result.2) (test result)) =
      lintegral Memo.uniformSequence (fun seeds =>
        test (run (fun first second => order.lt (rank first) (rank second))
          (InvImage.wf rank order.wf) runnable.reader (fun key => seeds (encode key)) client [])
          (recTable order rank encode selection (input, seeds))) := by
  simp only [← runnable.completion_empty encode] at jointMeasurable ⊢
  exact runnable.lazy_residual_from encode injective client [] test testMeasurable jointMeasurable

@[expose] def cacheAfter [DecidableEq Key] (runnable : Runnable order rank selection input)
    (client : Reader Key Value Answer) (cache : Cache Key Value) (table : Key → Value) : Cache Key Value :=
  (replay (fun first second => order.lt (rank first) (rank second))
    (InvImage.wf rank order.wf) runnable.reader table client cache).2

theorem lazy_replay [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    (client : Reader Key Value Answer) (cache : Cache Key Value)
    (test : (Answer × Cache Key Value) → (Key → Value) → ENNReal)
    (sections : ∀ result, ENNRealMeasurable (Space.pi fun _ : Key => target) (test result))
    (measurable : ENNRealMeasurable (Space.pi fun _ : Key => target)
      (fun table => test (client.eval table, runnable.cacheAfter client cache table) table)) :
    runnable.lazyJointFrom client cache (fun result =>
      lintegral (runnable.residual encode result.2) (test result)) =
        lintegral (runnable.residual encode cache)
          (fun table => test (client.eval table, runnable.cacheAfter client cache table) table) := by
  have measured : MeasurableMap (Space.pi fun _ : Nat => unitBorel) (Space.pi fun _ : Key => target)
      (fun seeds => runnable.completion cache (fun key => seeds (encode key))) :=
    MeasurableMap.comp (runnable.completion_measurable cache)
      (Space.pi_reindex (fun _ : Nat => unitBorel) encode)
  have observed (seeds : Nat → UnitInterval) :
      run (fun first second => order.lt (rank first) (rank second))
        (InvImage.wf rank order.wf) runnable.reader (fun key => seeds (encode key)) client cache =
      (client.eval (runnable.completion cache (fun key => seeds (encode key))),
        runnable.cacheAfter client cache (runnable.completion cache (fun key => seeds (encode key)))) := by
    apply Prod.ext
    · exact (run_complete _ (InvImage.wf rank order.wf) runnable.reader _ client cache).1
    · have replayed := congrArg Prod.snd (replay_complete _ (InvImage.wf rank order.wf)
        runnable.reader (fun key => seeds (encode key)) client cache)
      exact replayed.symm
  have correct := runnable.lazy_residual_from encode injective client cache test sections
    (by simp only [observed]; exact measurable.comp measured)
  simp only [observed] at correct
  exact correct.trans (lintegral_map Memo.uniformSequence _ measured measurable).symm

theorem lazy_complete_from [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    (client : Reader Key Value Answer) (cache : Cache Key Value)
    (test : Answer → (Key → Value) → ENNReal)
    (sections : ∀ answer, ENNRealMeasurable (Space.pi fun _ : Key => target) (test answer))
    (measurable : ENNRealMeasurable (Space.pi fun _ : Key => target)
      (fun table => test (client.eval table) table)) :
    runnable.lazyJointFrom client cache (fun result =>
      lintegral (runnable.residual encode result.2) (test result.1)) =
        lintegral (runnable.residual encode cache) (fun table => test (client.eval table) table) :=
  runnable.lazy_replay encode injective client cache (fun result => test result.1)
    (fun result => sections result.1) measurable

theorem lazy_eq_piRec [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    (client : Reader Key Value Answer) (test : Answer → ENNReal)
    (measurable : ENNRealMeasurable (Space.pi fun _ : Key => target)
      (fun table => test (client.eval table))) :
    runnable.lazy client [] test = lintegral (piRec order rank encode selection input)
      (fun table => test (client.eval table)) := by
  have correct := runnable.lazy_complete_from encode injective client [] (fun answer _ => test answer)
    (fun _ => ENNRealMeasurable.constant _ _) measurable
  simpa only [lazy, lintegral_const, (runnable.residual_probability encode _).univ_eq_one,
    ENNReal.mul_one, runnable.residual_empty] using correct

theorem lazy_eq_layered [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    {measure : Measure (Space.pi fun _ : Key => target)} (probability : measure.IsProbability)
    (layered : IsLayered order rank body input measure)
    (client : Reader Key Value Answer) (test : Answer → ENNReal)
    (measurable : ENNRealMeasurable (Space.pi fun _ : Key => target)
      (fun table => test (client.eval table))) :
    runnable.lazy client [] test = lintegral measure (fun table => test (client.eval table)) := by
  rw [piRec_unique order rank encode injective selection input probability layered]
  exact runnable.lazy_eq_piRec encode injective client test measurable

theorem lazy_event [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    {measure : Measure (Space.pi fun _ : Key => target)} (probability : measure.IsProbability)
    (layered : IsLayered order rank body input measure)
    (client : Reader Key Value Answer) (event : Set Answer)
    (eventMeasurable : (Space.pi fun _ : Key => target).Measurable (Set.preimage client.eval event)) :
    runnable.lazy client [] (ennrealIndicator event fun _ => ENNReal.one) =
      measure (Set.preimage client.eval event) := by
  have measured : ENNRealMeasurable (Space.pi fun _ : Key => target)
      (fun table => ennrealIndicator event (fun _ => ENNReal.one) (client.eval table)) :=
    ENNRealMeasurable.indicator eventMeasurable (ENNRealMeasurable.constant _ _)
  exact (runnable.lazy_eq_layered encode injective probability layered client _ measured).trans
    (apply_eq_lintegral_indicator measure eventMeasurable).symm

theorem lazy_complete [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    (client : Reader Key Value Answer) (test : (Key → Value) → ENNReal)
    (measurable : ENNRealMeasurable (Space.pi fun _ : Key => target) test) :
    runnable.lazyJoint client (fun result => lintegral (runnable.residual encode result.2) test) =
      lintegral (piRec order rank encode selection input) test := by
  rw [← runnable.residual_empty encode]
  exact runnable.lazy_complete_from encode injective client [] (fun _ => test) (fun _ => measurable) measurable

theorem lazy_complete_layered [DecidableEq Key] (runnable : Runnable order rank selection input)
    (encode : Key → Nat) (injective : Function.Injective encode)
    {measure : Measure (Space.pi fun _ : Key => target)} (probability : measure.IsProbability)
    (layered : IsLayered order rank body input measure)
    (client : Reader Key Value Answer) (test : (Key → Value) → ENNReal)
    (measurable : ENNRealMeasurable (Space.pi fun _ : Key => target) test) :
    runnable.lazyJoint client (fun result => lintegral (runnable.residual encode result.2) test) =
      lintegral measure test := by
  rw [piRec_unique order rank encode injective selection input probability layered]
  exact runnable.lazy_complete encode injective client test measurable

end Runnable

end
end Probability.Measure.Kernel.Demand
