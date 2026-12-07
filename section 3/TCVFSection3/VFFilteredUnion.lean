module

public import TCVFSection3.DegreeZeroCategories
public import Section5.FieldScissors
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Definition 3.3 · The filtered union `VF_*`

`VF_* = ⋃_k VF[k]` as a groupoid (`VFStarCat`): its objects are the first paper's `VFObject`s,
pairs `⟨k, A⟩` of a bound `k` and an object `A` of `VF[k]`, and its morphisms are all definable
bijections between the sets, across different bounds (`VFStarCat.Hom`).

* The inclusion `VF[k] → VF_*` is full and faithful (`VFCat.toStar`, `VFCat.toStarFullyFaithful`),
  and every object of `VF_*` lies in the image of the inclusion of its own bound.
* For `k ≤ k'`, raising the bound is a full and faithful functor `VF[k] → VF[k']`
  (`fieldObjectRaise`, `VFCat.raise`, `VFCat.raiseFullyFaithful`), compatible with the inclusions
  into `VF_*` up to the identity bijections of the sets (`VFCat.raiseCompToStarIso`).

So `VF_*` is the union of the increasing family of full subcategories `VF[k]`, and an object that
carries a redundant bound is isomorphic in `VF_*`, by the identity of its set, to the same object
with the larger bound.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open CategoryTheory

attribute [local instance] Preorder.topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
variable {L : Language} {E : Type*} (M : SortedStructure L E (CanonicalSort O))
  (S : SortedSubstructure M)

/-- **Definition 3.3**, the filtered union `VF_*`: an object is a bound `k` with an object of
`VF[k]` (the first paper's `VFObject`). -/
structure VFStarCat where
  /-- The object, with its bound. -/
  obj : VFObject M S

/-- A morphism of `VF_*`: a definable bijection between the sets, the bounds being arbitrary. -/
@[ext]
structure VFStarCat.Hom (A B : VFObject M S) where
  /-- The bijection. -/
  toEquiv : A.2.carrier ≃ B.2.carrier
  definable : DefinableRelation M S.carrier
    (fun a b => ∃ h : a ∈ A.2.carrier, (toEquiv ⟨a, h⟩).val = b)

/-- **`VF_*` is a groupoid**, with the composites and inverses of the definable bijections. -/
instance VFStarCat.instGroupoid : Groupoid (VFStarCat M S) where
  Hom A B := VFStarCat.Hom M S A.obj B.obj
  id A := ⟨Equiv.refl _, VFCat.definable_refl A.obj.2.definable⟩
  comp F G := ⟨F.toEquiv.trans G.toEquiv,
    VFCat.definable_trans F.toEquiv G.toEquiv F.definable G.definable⟩
  inv F := ⟨F.toEquiv.symm, VFCat.definable_symm F.toEquiv F.definable⟩
  id_comp F := VFStarCat.Hom.ext (Equiv.refl_trans F.toEquiv)
  comp_id F := VFStarCat.Hom.ext (Equiv.trans_refl F.toEquiv)
  assoc F G H := VFStarCat.Hom.ext (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := VFStarCat.Hom.ext (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := VFStarCat.Hom.ext (Equiv.self_trans_symm F.toEquiv)

omit [IsStrictOrderedRing K] hO in
/-- Two objects are isomorphic in `VF_*` exactly when their sets are definably equivalent. -/
theorem VFStarCat.nonempty_iso_iff (A B : VFStarCat M S) :
    Nonempty (A ≅ B) ↔ MixedDefinablyEquivalent M S A.obj.2.carrier B.obj.2.carrier := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.toEquiv, e.hom.definable⟩
  · rintro ⟨e, he⟩
    exact ⟨(Groupoid.isoEquivHom A B).symm ⟨e, he⟩⟩

/-- The inclusion `VF[k] → VF_*`. -/
@[expose]
def VFCat.toStar (k : ℕ) : VFCat M S k ⥤ VFStarCat M S where
  obj A := ⟨⟨k, A.obj⟩⟩
  map F := ⟨F.toEquiv, F.definable⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `VF[k] → VF_*` is full and faithful. -/
def VFCat.toStarFullyFaithful (k : ℕ) : (VFCat.toStar M S k).FullyFaithful where
  preimage F := ⟨F.toEquiv, F.definable⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

omit [IsStrictOrderedRing K] hO in
/-- Every object of `VF_*` is the image of an object of `VF[k]` for its own bound `k`. -/
theorem VFStarCat.eq_toStar (A : VFStarCat M S) :
    A = (VFCat.toStar M S A.obj.1).obj ⟨A.obj.2⟩ := by
  rcases A with ⟨k, A⟩
  rfl

variable {M S}

/-- An object of `VF[k]` is an object of `VF[k']` for `k ≤ k'`. -/
@[expose]
def fieldObjectRaise {k k' : ℕ} (h : k ≤ k') (A : FieldObject M S k) : FieldObject M S k' where
  vfArity := A.vfArity
  rvArity := A.rvArity
  carrier := A.carrier
  definable := A.definable
  dimension := A.dimension.trans h
  finiteFibers := A.finiteFibers

variable (M S)

/-- Raising the bound, `VF[k] → VF[k']` for `k ≤ k'`; the morphisms are unchanged. -/
@[expose]
def VFCat.raise {k k' : ℕ} (h : k ≤ k') : VFCat M S k ⥤ VFCat M S k' where
  obj A := ⟨fieldObjectRaise h A.obj⟩
  map F := ⟨F.toEquiv, F.definable⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Raising the bound is full and faithful. -/
def VFCat.raiseFullyFaithful {k k' : ℕ} (h : k ≤ k') : (VFCat.raise M S h).FullyFaithful where
  preimage F := ⟨F.toEquiv, F.definable⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Raising the bound and then including into `VF_*` is the inclusion of `VF[k]`, up to the
identity bijections of the sets. -/
def VFCat.raiseCompToStarIso {k k' : ℕ} (h : k ≤ k') :
    VFCat.raise M S h ⋙ VFCat.toStar M S k' ≅ VFCat.toStar M S k :=
  NatIso.ofComponents
    (fun A => Groupoid.isoEquivHom _ _ |>.symm
      ⟨Equiv.refl _, VFCat.definable_refl A.obj.definable⟩)
    (fun _ => VFStarCat.Hom.ext rfl)

end IntegrationTCVF.Section3
