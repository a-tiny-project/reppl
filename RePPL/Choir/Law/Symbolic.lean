module

public import RePPL.Choir.Semantics.Symbolic.Value
public import RePPL.Choir.Law.Table.Decision
public import RePPL.Choir.Law.Agreement

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type
open Probability.Real.Construction

/-- The symbolic law's reading at a draw `sample`: a real agrees when its affine
form denotes the point there, another atomic value when it is the point, and an
answer when the decision taken at `sample` agrees. -/
noncomputable abbrev reading (sample : Probability.Measure.Real.Carrier) :
    Law.Reading Semantics.Symbolic.Value.carrier where
  atomic
    | .unit => Eq
    | .bool => Eq
    | .atom => Eq
    | .nat => Eq
    | .real _ => fun value point => value.denote sample = point.val
    | .index _ => Eq
    | _ => fun _ _ => False
  answer related answer point := related (answer.at sample) point

noncomputable abbrev Agrees (sample : Probability.Measure.Real.Carrier) (ty : Ty) :
    Semantics.Symbolic.Value ty → (Meaning.Space.Types.space ty).Carrier → Prop :=
  Law.Agreement (reading sample) ty

noncomputable abbrev AgreesFields (sample : Probability.Measure.Real.Carrier) {children : Children}
    (fields : Fields children) :
    (sort ctor : Nat) →
      Semantics.Symbolic.Value.FieldsValue fields sort ctor →
      (Meaning.Space.Types.Fields.fieldSpace fields sort ctor).Carrier →
      Prop :=
  Law.AgreementFields (reading sample) fields

noncomputable abbrev AgreesFieldList (sample : Probability.Measure.Real.Carrier)
    {ctors : List (List Nat)} (fields : FieldList ctors) :
    (ctor : Nat) →
      Semantics.Symbolic.Value.FieldListValue fields ctor →
      (Meaning.Space.Types.FieldList.fieldSpace fields ctor).Carrier →
      Prop :=
  Law.AgreementFieldList (reading sample) fields

theorem agrees_real_affine (sample : Probability.Measure.Real.Carrier) (domain : Domain)
    (value : Semantics.Symbolic.Value.RealValue domain)
    (point : (Meaning.Space.Types.space (.real domain)).Carrier) :
    Agrees sample (.real domain) value point ↔ value.affine.denote sample = point.val :=
  Iff.rfl

noncomputable def DecisionAgrees (sample : Probability.Measure.Real.Carrier) (ty : Ty)
    (tree : Semantics.Draw.Decision (Semantics.Symbolic.Value ty))
    (point : (Meaning.Space.Types.space ty).Carrier) : Prop :=
  Agrees sample ty (tree.at sample) point

theorem DecisionAgrees.leaf {sample : Probability.Measure.Real.Carrier} {ty : Ty}
    {value : Semantics.Symbolic.Value ty} {point : (Meaning.Space.Types.space ty).Carrier}
    (related : Agrees sample ty value point) : DecisionAgrees sample ty (.leaf value) point :=
  related

theorem DecisionAgrees.bindM {sample : Probability.Measure.Real.Carrier} {source result : Ty}
    {tree : Semantics.Draw.Decision (Semantics.Symbolic.Value source)}
    {point : (Meaning.Space.Types.space source).Carrier}
    (related : DecisionAgrees sample source tree point)
    (continuation : Semantics.Symbolic.Value source →
      Option (Semantics.Draw.Decision (Semantics.Symbolic.Value result)))
    {answer : (Meaning.Space.Types.space result).Carrier}
    (preserves : ∀ value,
      Agrees sample source value point →
        ∀ selected,
          continuation value = some selected → DecisionAgrees sample result selected answer)
    {grown : Semantics.Draw.Decision (Semantics.Symbolic.Value result)}
    (ran : tree.bindM continuation = some grown) : DecisionAgrees sample result grown answer := by
  obtain ⟨selected, selectedRan, same⟩ := Semantics.Draw.Decision.bindM_at tree continuation ran sample
  change Agrees sample result (grown.at sample) answer
  rw [same]
  exact preserves (tree.at sample) related selected selectedRan

theorem agrees_real_draw (sample : Probability.Measure.Real.UnitInterval) :
    Agrees sample.val (.real .unitInterval) (.inr Semantics.Draw.Affine.draw) sample :=
  Semantics.Draw.Affine.denote_draw sample.val

theorem agrees_real_add {sample : Probability.Measure.Real.Carrier} {left right result : Domain}
    {first : Semantics.Symbolic.Value.RealValue left}
    {second : Semantics.Symbolic.Value.RealValue right}
    {a : (Meaning.Space.Types.space (.real left)).Carrier}
    {b : (Meaning.Space.Types.space (.real right)).Carrier}
    {answer : (Meaning.Space.Types.space (.real result)).Carrier}
    (firstRelated : Agrees sample (.real left) first a)
    (secondRelated : Agrees sample (.real right) second b)
    (same : answer.val = Dedekind.add a.val b.val) :
    Agrees sample (.real result) (.inr (first.affine.add second.affine)) answer := by
  change (first.affine.add second.affine).denote sample = answer.val
  rw [Semantics.Draw.Affine.denote_add, (agrees_real_affine sample left first a).mp firstRelated,
    (agrees_real_affine sample right second b).mp secondRelated, same]

theorem agrees_real_sub {sample : Probability.Measure.Real.Carrier} {left right result : Domain}
    {first : Semantics.Symbolic.Value.RealValue left}
    {second : Semantics.Symbolic.Value.RealValue right}
    {a : (Meaning.Space.Types.space (.real left)).Carrier}
    {b : (Meaning.Space.Types.space (.real right)).Carrier}
    {answer : (Meaning.Space.Types.space (.real result)).Carrier}
    (firstRelated : Agrees sample (.real left) first a)
    (secondRelated : Agrees sample (.real right) second b)
    (same : answer.val = Dedekind.sub a.val b.val) :
    Agrees sample (.real result) (.inr (first.affine.sub second.affine)) answer := by
  change (first.affine.sub second.affine).denote sample = answer.val
  rw [Semantics.Draw.Affine.denote_sub, (agrees_real_affine sample left first a).mp firstRelated,
    (agrees_real_affine sample right second b).mp secondRelated, same]

theorem agrees_real_neg {sample : Probability.Measure.Real.Carrier} {domain result : Domain}
    {value : Semantics.Symbolic.Value.RealValue domain}
    {point : (Meaning.Space.Types.space (.real domain)).Carrier}
    {answer : (Meaning.Space.Types.space (.real result)).Carrier}
    (related : Agrees sample (.real domain) value point)
    (same : answer.val = Dedekind.neg point.val) :
    Agrees sample (.real result) (.inr value.affine.neg) answer := by
  change value.affine.neg.denote sample = answer.val
  rw [Semantics.Draw.Affine.denote_neg, (agrees_real_affine sample domain value point).mp related,
    same]

theorem agrees_real_mul {sample : Probability.Measure.Real.Carrier} {left right result : Domain}
    {first : Semantics.Symbolic.Value.RealValue left}
    {second : Semantics.Symbolic.Value.RealValue right} {product : Semantics.Draw.Affine}
    {a : (Meaning.Space.Types.space (.real left)).Carrier}
    {b : (Meaning.Space.Types.space (.real right)).Carrier}
    {answer : (Meaning.Space.Types.space (.real result)).Carrier}
    (firstRelated : Agrees sample (.real left) first a)
    (secondRelated : Agrees sample (.real right) second b)
    (found : first.affine.mul? second.affine = some product)
    (same : answer.val = Dedekind.mul a.val b.val) :
    Agrees sample (.real result) (.inr product) answer := by
  change product.denote sample = answer.val
  rw [Semantics.Draw.Affine.mul?_sound found,
    (agrees_real_affine sample left first a).mp firstRelated,
    (agrees_real_affine sample right second b).mp secondRelated, same]

theorem agrees_real_div {sample : Probability.Measure.Real.Carrier} {left right result : Domain}
    {first : Semantics.Symbolic.Value.RealValue left}
    {second : Semantics.Symbolic.Value.RealValue right} {quotient : Semantics.Draw.Affine}
    {a : (Meaning.Space.Types.space (.real left)).Carrier}
    {b : (Meaning.Space.Types.space (.real right)).Carrier}
    {answer : (Meaning.Space.Types.space (.real result)).Carrier}
    (firstRelated : Agrees sample (.real left) first a)
    (secondRelated : Agrees sample (.real right) second b)
    (found : first.affine.div? second.affine = some quotient)
    (same : answer.val = Dedekind.div a.val b.val) :
    Agrees sample (.real result) (.inr quotient) answer := by
  change quotient.denote sample = answer.val
  rw [Semantics.Draw.Affine.div?_sound found,
    (agrees_real_affine sample left first a).mp firstRelated,
    (agrees_real_affine sample right second b).mp secondRelated, same]

theorem agrees_real_compare {sample : Probability.Measure.Real.Carrier} {left right : Domain}
    {first : Semantics.Symbolic.Value.RealValue left}
    {second : Semantics.Symbolic.Value.RealValue right}
    {a : (Meaning.Space.Types.space (.real left)).Carrier}
    {b : (Meaning.Space.Types.space (.real right)).Carrier} {cut : Semantics.Draw.Affine.Cut}
    (firstRelated : Agrees sample (.real left) first a)
    (secondRelated : Agrees sample (.real right) second b)
    (found : first.affine.compare? second.affine = some cut) :
    cut.holds sample = true ↔ Dedekind.lt a.val b.val := by
  rw [Semantics.Draw.Affine.compare?_sound found,
    (agrees_real_affine sample left first a).mp firstRelated,
    (agrees_real_affine sample right second b).mp secondRelated]

end RePPL.Choir.Law.Symbolic
