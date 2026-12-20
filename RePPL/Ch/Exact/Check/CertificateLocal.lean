module

public import RePPL.Ch.Exact.Check.CertificateFold

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Finite

namespace Cert

variable {children : Syntax.Type.Children} (fields : Syntax.Type.Fields children)
  (results : List Syntax.Type.Ty)
  (algebra : (Syntax.Type.Ty.algebra fields results).denote Exact.Core.base)
  (algebraCert : Exact.Check.Certificate.Cert (Syntax.Type.Ty.algebra fields results))

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.nodeValue {sort : Nat}
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (field : fields.fieldDenote Exact.Core.base sort ctor.val)
    (kids : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
      (results.getD ((Syntax.Type.Children.signature children).childSort sort ctor index)
          .unit).denote
        Exact.Core.base) : (results.getD sort .unit).denote Exact.Core.base :=
  fields.algebraAt Exact.Core.base (fun sort => results.getD sort .unit)
    (fun sort => results.getD sort .unit) algebra sort
    (fields.closeLayer Exact.Core.base (fun sort => results.getD sort .unit) sort
      ⟨ctor, field, kids⟩)

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.nodeCert {sort : Nat}
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (field : fields.fieldDenote Exact.Core.base sort ctor.val)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort))
    (kids : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
      (results.getD ((Syntax.Type.Children.signature children).childSort sort ctor index)
            .unit).denote
          Exact.Core.base ×
        Exact.Check.Certificate.Cert (results.getD
          ((Syntax.Type.Children.signature children).childSort sort ctor index) .unit)) :
    Option (Exact.Check.Certificate.Cert (results.getD sort .unit)) :=
  fields.algebraCertAt (fun sort => results.getD sort .unit) (fun sort => results.getD sort .unit)
    algebraCert sort
    (fields.closeLayer Exact.Core.base (fun sort => results.getD sort .unit) sort
      ⟨ctor, field, fun index => (kids index).1⟩)
    (fields.closeCert (fun sort => results.getD sort .unit) sort ctor
      (cert [] sort ctor.val, fun index => (kids index).2))

def _root_.RePPL.Ch.Exact.Check.Certificate.Cert.ActualNodes
    (holds : (sort : Nat) →
      (results.getD sort .unit).denote Exact.Core.base →
      Exact.Check.Certificate.Cert (results.getD sort .unit) →
      Prop) :
    {sort : Nat} →
      (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base →
      Exact.Check.Certificate.Cert (.data children fields sort) →
      Prop
  | sort, .node ctor field kids, cert =>
      (∀ index,
          ActualNodes holds (kids index) (Exact.Check.Certificate.Cert.child cert index.val _)) ∧
        ∀ found : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
            (results.getD ((Syntax.Type.Children.signature children).childSort sort ctor index) .unit).denote Exact.Core.base ×
              Exact.Check.Certificate.Cert (results.getD ((Syntax.Type.Children.signature children).childSort sort ctor index) .unit),
          (∀ index,
              Exact.Check.Certificate.Cert.fold fields results algebra algebraCert (kids index)
                    (Exact.Check.Certificate.Cert.child cert index.val _) = some (found index) ∧
                holds _ (found index).1 (found index).2) →
            ∃ resultCert,
              Exact.Check.Certificate.Cert.nodeCert fields results algebraCert ctor field cert
                    found = some resultCert ∧
                holds sort
                  (Exact.Check.Certificate.Cert.nodeValue fields results algebra ctor field
                    fun index => (found index).1)
                  resultCert

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.fold_node {sort : Nat}
    (ctor : (Syntax.Type.Children.signature children).Ctor sort)
    (field : fields.fieldDenote Exact.Core.base sort ctor.val)
    (kids : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
      (Syntax.Type.Ty.data children fields
          ((Syntax.Type.Children.signature children).childSort sort ctor index)).denote
        Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort))
    (found : (index : Fin ((Syntax.Type.Children.signature children).arity sort ctor)) →
      (results.getD ((Syntax.Type.Children.signature children).childSort sort ctor index)
            .unit).denote
          Exact.Core.base ×
        Exact.Check.Certificate.Cert (results.getD
          ((Syntax.Type.Children.signature children).childSort sort ctor index) .unit))
    (kidsFound : ∀ index,
      Exact.Check.Certificate.Cert.fold fields results algebra algebraCert (kids index)
          (Exact.Check.Certificate.Cert.child cert index.val _) = some (found index)) :
    Exact.Check.Certificate.Cert.fold fields results algebra algebraCert
        (Probability.Tree.node ctor field kids : (Syntax.Type.Ty.data children fields sort).denote
          Exact.Core.base)
        cert =
      (Exact.Check.Certificate.Cert.nodeCert fields results algebraCert ctor field cert found).map
        fun resultCert =>
          (Exact.Check.Certificate.Cert.nodeValue fields results algebra ctor field fun index =>
              (found index).1,
            resultCert) := by
  change (Probability.Fin.optionPi (fun index =>
    Exact.Check.Certificate.Cert.fold fields results algebra algebraCert (kids index) (Exact.Check.Certificate.Cert.child cert index.val _))).bind _ = _
  rw [(Probability.Fin.optionPi_eq_some _ _).mpr kidsFound]
  change (Exact.Check.Certificate.Cert.nodeCert fields results algebraCert ctor field cert found).bind _ = _
  cases Exact.Check.Certificate.Cert.nodeCert fields results algebraCert ctor field cert found <;>
    rfl

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.fold_of_actualNodes
    (holds : (sort : Nat) →
      (results.getD sort .unit).denote Exact.Core.base →
      Exact.Check.Certificate.Cert (results.getD sort .unit) →
      Prop)
    {sort : Nat} (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort))
    (local_ : Exact.Check.Certificate.Cert.ActualNodes fields results algebra algebraCert holds tree
      cert) :
    ∃ folded,
      Exact.Check.Certificate.Cert.fold fields results algebra algebraCert tree cert = some folded ∧
        folded.1 =
          Probability.Tree.fold
            (fun sort layer =>
              fields.algebraAt Exact.Core.base (fun sort => results.getD sort .unit)
                (fun sort => results.getD sort .unit) algebra sort
                (fields.closeLayer Exact.Core.base (fun sort => results.getD sort .unit) sort
                  layer))
            tree ∧
        holds sort folded.1 folded.2 := by
  suffices success : ∃ folded, Exact.Check.Certificate.Cert.fold fields results algebra algebraCert tree cert = some folded ∧
      holds sort folded.1 folded.2 by
    obtain ⟨folded, found, held⟩ := success
    exact ⟨folded, found, Exact.Check.Certificate.Cert.fold_value fields results algebra algebraCert tree cert folded found, held⟩
  induction tree with
  | node ctor field kids induction =>
      have each := fun index =>
        induction index (Exact.Check.Certificate.Cert.child cert index.val _) (local_.1 index)
      let found := fun index => Classical.choose (each index)
      have kidsSpec := fun index => Classical.choose_spec (each index)
      obtain ⟨resultCert, certFound, held⟩ := local_.2 found kidsSpec
      refine ⟨(Exact.Check.Certificate.Cert.nodeValue fields results algebra ctor field fun index =>
            (found index).1,
          resultCert),
        ?_, held⟩
      rw [Exact.Check.Certificate.Cert.fold_node fields results algebra algebraCert ctor field kids
          cert found fun index => (kidsSpec index).1,
        certFound]
      rfl

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.actualNodes_of_fold {sort : Nat}
    (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort))
    (success : (Exact.Check.Certificate.Cert.fold fields results algebra algebraCert tree
        cert).isSome = true) :
    Exact.Check.Certificate.Cert.ActualNodes fields results algebra algebraCert (fun _ _ _ => True)
      tree cert := by
  induction tree with
  | node ctor field kids induction =>
      obtain ⟨folded, found⟩ := Option.isSome_iff_exists.mp success
      change (Probability.Fin.optionPi (fun index =>
        Exact.Check.Certificate.Cert.fold fields results algebra algebraCert (kids index)
          (Exact.Check.Certificate.Cert.child cert index.val _))).bind _ = _ at found
      obtain ⟨kidsResults, kidsFound, rest⟩ := Option.bind_eq_some_iff.mp found
      have each := (Probability.Fin.optionPi_eq_some _ _).mp kidsFound
      refine ⟨fun index => induction index _ (by rw [each index]; rfl), fun other otherFound => ?_⟩
      have same : other = kidsResults := funext fun index =>
        Option.some.inj ((otherFound index).1.symm.trans (each index))
      subst same
      obtain ⟨resultCert, certFound, _⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨resultCert, certFound, trivial⟩

theorem _root_.RePPL.Ch.Exact.Check.Certificate.Cert.actualNodes_true_iff {sort : Nat}
    (tree : (Syntax.Type.Ty.data children fields sort).denote Exact.Core.base)
    (cert : Exact.Check.Certificate.Cert (.data children fields sort)) :
    Exact.Check.Certificate.Cert.ActualNodes fields results algebra algebraCert (fun _ _ _ => True)
        tree cert ↔
      (Exact.Check.Certificate.Cert.fold fields results algebra algebraCert tree cert).isSome =
        true := by
  constructor
  · intro local_
    obtain ⟨folded, found, _⟩ :=
      Exact.Check.Certificate.Cert.fold_of_actualNodes fields results algebra algebraCert _ tree cert local_
    rw [found]
    rfl
  · exact Exact.Check.Certificate.Cert.actualNodes_of_fold fields results algebra algebraCert tree
      cert

instance _root_.RePPL.Ch.Exact.Check.Certificate.Cert.instDecidableActualNodesTrue {sort : Nat}
    (tree : (Syntax.Type.Ty.data children fields sort).denote RePPL.Ch.Exact.Core.base)
    (cert : RePPL.Ch.Exact.Check.Certificate.Cert (.data children fields sort)) :
    Decidable (RePPL.Ch.Exact.Check.Certificate.Cert.ActualNodes fields results algebra algebraCert
      (fun _ _ _ => True) tree cert) :=
  decidable_of_iff _
    (RePPL.Ch.Exact.Check.Certificate.Cert.actualNodes_true_iff fields results algebra algebraCert
      tree cert).symm

end Cert

end RePPL.Ch.Finite
