module

public import Probability.QuasiBorel.Initial
public import Probability.QuasiBorel.Pi
public import Probability.QuasiBorel.Sum

set_option autoImplicit false

/-!
# Nested sums and products of a list of spaces

A list of spaces folds to one space in two ways: as a right-nested binary sum
`a + (b + (c + …))`, and as a right-nested binary product `a × (b × (c × …))`.
A one-element list folds to its element, and the empty list to the initial space
for sums and to the terminal space for products, so no summand or factor is added.
Products are over spaces with carriers in `Type`, where the terminal space lives.
Each fold is isomorphic to the indexed form over the list's positions: the sum
to the dependent coproduct `sigma`, and the product to `pi`. A syntax that spells
finite sums and products as nested binary ones reaches indexed families through
these isomorphisms, as RePPL's data types reach the layers of
[trees](Tree.lean).

A product over `Fin (n + 1)` is also its first factor times the product over the
rest, and a family of morphisms between the fibres of two dependent coproducts
acts on the coproducts (`sigmaMap`), keeping inverse pairs inverse.
-/

namespace Probability.QuasiBorel.Space

public section

universe u v w x

variable {Ω : Type u} {source : Source Ω}

/-- The right-nested binary sum of a list of spaces. -/
@[expose] def sumOf : List (Space.{u, v} source) → Space.{u, v} source
  | [] => initial source
  | [space] => space
  | space :: next :: rest => sum space (sumOf (next :: rest))

/-- The right-nested binary product of a list of spaces with carriers in `Type`. -/
@[expose] def productOf : List (Space.{u, 0} source) → Space.{u, 0} source
  | [] => terminal source
  | [space] => space
  | space :: next :: rest => product space (productOf (next :: rest))

/-- A list's spaces indexed by position. -/
@[expose, reducible] def entries (spaces : List (Space.{u, v} source)) :
    Fin spaces.length → Space.{u, v} source :=
  spaces.get

/-- Each tail position is one position further along the whole list. -/
@[expose] def sigmaShift (head : Space.{u, v} source) (tail : List (Space.{u, v} source)) :
    Hom (sigma (entries tail)) (sigma (entries (head :: tail))) :=
  sigmaCopair fun index => sigmaMk (entries (head :: tail)) index.succ

/-- The nested sum as the dependent coproduct over positions. -/
@[expose] def sumOfSigma : (spaces : List (Space.{u, v} source)) →
    Hom (sumOf spaces) (sigma (entries spaces))
  | [] => initiate _
  | [space] => sigmaMk (entries [space]) ⟨0, Nat.zero_lt_one⟩
  | space :: next :: rest =>
      copair (sigmaMk (entries (space :: next :: rest)) ⟨0, Nat.zero_lt_succ _⟩)
        (Hom.comp (sigmaShift space (next :: rest)) (sumOfSigma (next :: rest)))

/-- The dependent coproduct over positions as the nested sum. -/
@[expose] def sigmaSumOf : (spaces : List (Space.{u, v} source)) →
    Hom (sigma (entries spaces)) (sumOf spaces)
  | [] => sigmaCopair fun index => index.elim0
  | [space] =>
      sigmaCopair (Fin.cases (motive := fun index => Hom (entries [space] index) space)
        (Hom.identity space) fun index => index.elim0)
  | space :: next :: rest =>
      sigmaCopair (Fin.cases
        (motive := fun index => Hom (entries (space :: next :: rest) index)
          (sumOf (space :: next :: rest)))
        (inl space (sumOf (next :: rest))) fun index =>
          Hom.comp (inr space (sumOf (next :: rest)))
            (Hom.comp (sigmaSumOf (next :: rest)) (sigmaMk (entries (next :: rest)) index)))

/-- Reading the nested sum by position and back is the identity. -/
theorem sigmaSumOf_sumOfSigma : (spaces : List (Space.{u, v} source)) →
    Hom.comp (sigmaSumOf spaces) (sumOfSigma spaces) = Hom.identity (sumOf spaces)
  | [] => Hom.ext fun point => point.elim
  | [_] => Hom.ext fun _ => rfl
  | _ :: next :: rest => Hom.ext fun
      | .inl _ => rfl
      | .inr point =>
          congrArg _root_.Sum.inr (congrArg (fun morphism : Hom _ _ => morphism point)
            (sigmaSumOf_sumOfSigma (next :: rest)))

/-- Reading the coproduct over positions as the nested sum and back is the
identity. -/
theorem sumOfSigma_sigmaSumOf : (spaces : List (Space.{u, v} source)) →
    Hom.comp (sumOfSigma spaces) (sigmaSumOf spaces) = Hom.identity (sigma (entries spaces))
  | [] => Hom.ext fun point => point.1.elim0
  | [_] => Hom.ext fun
      | ⟨⟨0, _⟩, _⟩ => rfl
  | space :: next :: rest => Hom.ext fun
      | ⟨⟨0, _⟩, _⟩ => rfl
      | ⟨⟨index + 1, bound⟩, point⟩ => by
          have tail := congrArg
            (fun morphism : Hom (sigma (entries (next :: rest))) (sigma (entries (next :: rest))) =>
              morphism ⟨⟨index, Nat.lt_of_succ_lt_succ bound⟩, point⟩)
            (sumOfSigma_sigmaSumOf (next :: rest))
          exact congrArg (fun entry : (sigma (entries (next :: rest))).Carrier =>
            (sigmaShift space (next :: rest) entry : (sigma (entries (space :: next :: rest))).Carrier)) tail

/-- The nested product as the product over positions. -/
@[expose] def productOfPi : (spaces : List (Space.{u, 0} source)) →
    Hom (productOf spaces) (pi (entries spaces))
  | [] => tuple fun index => index.elim0
  | [space] =>
      tuple (Fin.cases (motive := fun index => Hom space (entries [space] index))
        (Hom.identity space) fun index => index.elim0)
  | space :: next :: rest =>
      tuple (Fin.cases
        (motive := fun index => Hom (productOf (space :: next :: rest))
          (entries (space :: next :: rest) index))
        (first space (productOf (next :: rest))) fun index =>
          Hom.comp (project (entries (next :: rest)) index)
            (Hom.comp (productOfPi (next :: rest)) (second space (productOf (next :: rest)))))

/-- The product over positions as the nested product. -/
@[expose] def piProductOf : (spaces : List (Space.{u, 0} source)) →
    Hom (pi (entries spaces)) (productOf spaces)
  | [] => terminate _
  | [space] => project (entries [space]) ⟨0, Nat.zero_lt_one⟩
  | space :: next :: rest =>
      pair (project (entries (space :: next :: rest)) ⟨0, Nat.zero_lt_succ _⟩)
        (Hom.comp (piProductOf (next :: rest))
          (tuple fun index => project (entries (space :: next :: rest)) index.succ))

/-- Reading the nested product by position and back is the identity. -/
theorem piProductOf_productOfPi : (spaces : List (Space.{u, 0} source)) →
    Hom.comp (piProductOf spaces) (productOfPi spaces) = Hom.identity (productOf spaces)
  | [] => Hom.ext fun _ => rfl
  | [_] => Hom.ext fun _ => rfl
  | _ :: next :: rest => Hom.ext fun point =>
      congrArg (Prod.mk point.1) (congrArg (fun morphism : Hom _ _ => morphism point.2)
        (piProductOf_productOfPi (next :: rest)))

/-- Reading the product over positions as the nested product and back is the
identity. -/
theorem productOfPi_piProductOf : (spaces : List (Space.{u, 0} source)) →
    Hom.comp (productOfPi spaces) (piProductOf spaces) = Hom.identity (pi (entries spaces))
  | [] => Hom.ext fun _ => funext fun index => index.elim0
  | [_] => Hom.ext fun _ => funext fun
      | ⟨0, _⟩ => rfl
  | _ :: next :: rest => Hom.ext fun point => funext fun
      | ⟨0, _⟩ => rfl
      | ⟨index + 1, bound⟩ =>
          congrFun (congrArg
            (fun morphism : Hom (pi (entries (next :: rest))) (pi (entries (next :: rest))) =>
              morphism fun tail => point tail.succ)
            (productOfPi_piProductOf (next :: rest))) ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- A product over `Fin (n + 1)` as its first factor times the product over
the rest. -/
@[expose] def piSplit {count : Nat} (spaces : Fin (count + 1) → Space.{u, v} source) :
    Hom (pi spaces) (product (spaces 0) (pi fun index : Fin count => spaces index.succ)) :=
  pair (project spaces 0) (tuple fun index : Fin count => project spaces index.succ)

/-- The first factor and the product over the rest as one product over
`Fin (n + 1)`. -/
@[expose] def piJoin {count : Nat} (spaces : Fin (count + 1) → Space.{u, v} source) :
    Hom (product (spaces 0) (pi fun index : Fin count => spaces index.succ)) (pi spaces) :=
  tuple (Fin.cases (motive := fun index => Hom (product (spaces 0) (pi fun index : Fin count => spaces index.succ))
      (spaces index))
    (first _ _) fun index => Hom.comp (project (fun index : Fin count => spaces index.succ) index) (second _ _))

theorem piJoin_piSplit {count : Nat} (spaces : Fin (count + 1) → Space.{u, v} source) :
    Hom.comp (piJoin spaces) (piSplit spaces) = Hom.identity (pi spaces) :=
  Hom.ext fun _ => funext fun index => Fin.cases rfl (fun _ => rfl) index

theorem piSplit_piJoin {count : Nat} (spaces : Fin (count + 1) → Space.{u, v} source) :
    Hom.comp (piSplit spaces) (piJoin spaces) =
      Hom.identity (product (spaces 0) (pi fun index : Fin count => spaces index.succ)) :=
  Hom.ext fun _ => rfl

/-- A family of morphisms between the fibres of two dependent coproducts over
one index, acting on the coproducts. -/
@[expose] def sigmaMap {ι : Type w} {spaces : ι → Space.{u, v} source}
    {images : ι → Space.{u, x} source} (maps : ∀ index, Hom (spaces index) (images index)) :
    Hom (sigma spaces) (sigma images) :=
  sigmaCopair fun index => Hom.comp (sigmaMk images index) (maps index)

/-- Fibrewise inverse pairs give an inverse pair on the coproducts. -/
theorem sigmaMap_inverse {ι : Type w} {spaces : ι → Space.{u, v} source}
    {images : ι → Space.{u, x} source} (maps : ∀ index, Hom (spaces index) (images index))
    (inverses : ∀ index, Hom (images index) (spaces index))
    (inverse : ∀ index, Hom.comp (inverses index) (maps index) = Hom.identity (spaces index)) :
    Hom.comp (sigmaMap inverses) (sigmaMap maps) = Hom.identity (sigma spaces) :=
  Hom.ext fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun morphism : Hom _ _ => morphism point.2) (inverse point.1))

end

end Probability.QuasiBorel.Space
