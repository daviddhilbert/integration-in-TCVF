module

public import TCVFSection3.DegreeZeroCategories
public import TCVFSection3.Remark35Groupoid

/-!
# Definition 3.6 · `μRV[0] ≌ μVF[0]/∼` and `μΓRV[0] ≌ μΓVF[0]/∼`

The equivalences in degree `0` between the categories with volume forms of Definitions 3.4 and
3.10, as equivalences of categories.

* `μRV[0]` and `μΓRV[0]` are the groupoids `MuRVZeroCat S` and `MuGammaRVZeroCat S`. Their objects
  are the objects of degree `0` (`MuRVObject`, `MuGammaRVObject`) and their morphisms are the
  morphisms of Definition 3.10 (`MuRVObject.Hom`, `MuGammaRVObject.Hom`). In degree `0` the
  conditions on the Jacobians reduce to the preservation of the volume forms
  (`MuRVObject.Hom.form_eq_zero`, `MuRVObject.Hom.ofZero`), so the identities, composites and
  inverses are those of the underlying definable bijections.
* In degree `0` the congruence `∼` of Remark 3.5 is equality: the only definable set of
  `VF`-dimension less than `0` is empty, and an essential bijection of degree `0` is defined
  everywhere (`DegreeZero.congruent_iff_eq`). Hence the quotient functor
  `μVF[0] ⥤ μVF[0]/∼` is an equivalence (`muVFZeroQuotientEquivalence`), and likewise for `μΓVF`
  (`muGammaVFZeroQuotientEquivalence`). Every morphism of `μVF[0]` and `μΓVF[0]` is invertible.
* The functor `μRV[0] ⥤ μVF[0]` sends a set `U ⊆ RV₀^r` to the same set without `VF`-coordinates
  (`MuRVObject.toVF0`) and a definable bijection to the same bijection (`muRVZeroToVF`). It is
  full and faithful (`muRVZeroToVFFullyFaithful`) and essentially surjective (every object of
  `μVF[0]` is a finite definable set in `RV₀` with a volume form, `MuVFObject.toRV0`).

The equivalences of Definition 3.6 are `muRVZeroEquivalenceVF : μRV[0] ≌ μVF[0]` and
`muGammaRVZeroEquivalenceVF : μΓRV[0] ≌ μΓVF[0]`, given by the functors `muRVZeroToVF` and
`muGammaRVZeroToVF`, and their companions `muRVZeroEquivalence : μRV[0] ≌ μVF[0]/∼` and
`muGammaRVZeroEquivalence : μΓRV[0] ≌ μΓVF[0]/∼` with the quotients of Remark 3.5, under the
inputs `MuVFInputs S` with which the categories `μVF[0]`, `μΓVF[0]` and their quotients are
formed (module `Remark35Groupoid`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open CategoryTheory

attribute [local instance] Preorder.topology

set_option backward.isDefEq.respectTransparency false

/-! ### Morphisms of `μRV[k]` and `μΓRV[k]` are determined by their bijections -/

section Ext

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} {E : Type*}
  {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M} {k : ℕ}

/-- A morphism of `μRV[k]` is determined by its bijection. -/
theorem FormedSet.RVHom.ext_toEquiv {U V : FormedSet (O := O) k (RV0 O)}
    {F G : FormedSet.RVHom M S U V} (h : F.toEquiv = G.toEquiv) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- A morphism of `μΓRV[k]` is determined by its bijection. -/
theorem FormedSet.GammaHom.ext_toEquiv {U V : FormedSet (O := O) k (SignedValueGroup O)}
    {F G : FormedSet.GammaHom M S U V} (h : F.toEquiv = G.toEquiv) : F = G := by
  cases F
  cases G
  cases h
  rfl

end Ext

section Canonical

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language} [L.Structure K] [L.Structure (Residue O)]
  {E : Type*} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

open DegreeZero

/-! ### Essential bijections of degree `0` -/

namespace DegreeZero

variable {r r' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}

theorem definable_emptyMixed :
    SortedDefinableOver M₀ S.carrier
      (∅ : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))) := by
  simpa using SortedDefinableOver.iUnion (M := M₀) (A := S.carrier)
    (B := fun i : Fin 0 => (i.elim0 : Set (SortedAssignment (CanonicalSort O)
      (MixedVariables 0 (Fin r)))))

/-- Essential bijections of degree `0` with the same values are equal: both are defined on the
whole of `A` and onto the whole of `B`. -/
theorem essentialBijection_ext {F G : EssentialBijection (M := M₀) (S := S) 0 A B}
    (h : ∀ x (hF : x ∈ F.domain) (hG : x ∈ G.domain),
      (F.equiv ⟨x, hF⟩).val = (G.equiv ⟨x, hG⟩).val) : F = G :=
  EssentialBijection.ext' (F.domain_eq_of_zero.trans G.domain_eq_of_zero.symm)
    (F.range_eq_of_zero.trans G.range_eq_of_zero.symm) h

/-- **In degree `0` the congruence `∼` of Remark 3.5 is equality.** -/
theorem congruent_iff_eq {F G : EssentialBijection (M := M₀) (S := S) 0 A B} :
    F.Congruent G ↔ F = G := by
  constructor
  · rintro ⟨N, -, hN, h⟩
    rw [vfDimLT_iff] at hN
    exact essentialBijection_ext fun x hF hG => h ⟨x, hF⟩ ⟨x, hG⟩ rfl (by simp [hN])
  · rintro rfl
    refine ⟨∅, definable_emptyMixed, vfDimLT_empty 0, fun x y hxy _ => ?_⟩
    obtain rfl : x = y := Subtype.ext hxy
    rfl

theorem toEquivZero_ofEquivZero (hA : SortedDefinableOver M₀ S.carrier A)
    (hB : SortedDefinableOver M₀ S.carrier B) (F : A ≃ B)
    (hF : DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A, (F ⟨a, h⟩).val = b)) :
    (EssentialBijection.ofEquivZero hA hB F hF).toEquivZero = F :=
  Equiv.ext fun _ => rfl

theorem toEquivZero_apply_val (F : EssentialBijection (M := M₀) (S := S) 0 A B) (x : A)
    (h : x.val ∈ F.domain) : (F.toEquivZero x).val = (F.equiv ⟨x.val, h⟩).val :=
  rfl

end DegreeZero

/-! ### Morphisms of `μVF[0]` and `μΓVF[0]` -/

/-- The morphism of `μVF[0]` given by a definable bijection that preserves the volume forms. -/
@[expose]
def MuVFObject.Hom.ofZero {A B : MuVFObject M₀ S 0} (F : A.carrier ≃ B.carrier)
    (hF : DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A.carrier, (F ⟨a, h⟩).val = b))
    (hω : ∀ x, A.form x = B.form (F x)) : A.Hom B :=
  ⟨EssentialBijection.ofEquivZero A.definable B.definable F hF, ⟨∅, definable_emptyMixed,
    vfDimLT_iff.mpr rfl, fun x _ =>
      ⟨1, (EssentialBijection.ofEquivZero A.definable B.definable F hF).hasVFJacobian_of_zero x,
        by rw [map_one, mul_one (B.form _)]; exact hω x⟩⟩⟩

/-- **A morphism of `μVF[0]` preserves the volume forms** at every point. -/
theorem MuVFObject.Hom.form_eq_zero {A B : MuVFObject M₀ S 0} (G : A.Hom B) (x : A.carrier) :
    A.form x = B.form (G.toEssential.toEquivZero x) := by
  obtain ⟨N, -, hN, hx⟩ := G.generic
  rw [vfDimLT_iff] at hN
  obtain ⟨J, ⟨U, g, -, -, -, hJ⟩, h⟩ :=
    hx ⟨x.val, G.toEssential.domain_eq_of_zero.symm ▸ x.property⟩ (by simp [hN])
  rw [(hasVFJacobianAt_iff _ _ _).mp hJ, map_one] at h
  rw [h, mul_one (B.form _)]
  rfl

/-- The morphism of `μΓVF[0]` given by a definable bijection that preserves the volume forms. -/
@[expose]
def MuGammaVFObject.Hom.ofZero {A B : MuGammaVFObject M₀ S 0} (F : A.carrier ≃ B.carrier)
    (hF : DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A.carrier, (F ⟨a, h⟩).val = b))
    (hω : ∀ x, A.form x = B.form (F x)) : A.Hom B :=
  ⟨EssentialBijection.ofEquivZero A.definable B.definable F hF, ⟨∅, definable_emptyMixed,
    vfDimLT_iff.mpr rfl, fun x _ =>
      ⟨1, (EssentialBijection.ofEquivZero A.definable B.definable F hF).hasVFJacobian_of_zero x,
        by
          rw [map_one]
          exact (congrArg (fun c : SignedValueGroup O => (c : WithZero (SignedValueGroup O)))
            (hω x)).trans (mul_one _).symm⟩⟩⟩

/-- **A morphism of `μΓVF[0]` preserves the volume forms** at every point. -/
theorem MuGammaVFObject.Hom.form_eq_zero {A B : MuGammaVFObject M₀ S 0} (G : A.Hom B)
    (x : A.carrier) : A.form x = B.form (G.toEssential.toEquivZero x) := by
  obtain ⟨N, -, hN, hx⟩ := G.generic
  rw [vfDimLT_iff] at hN
  obtain ⟨J, ⟨U, g, -, -, -, hJ⟩, h⟩ :=
    hx ⟨x.val, G.toEssential.domain_eq_of_zero.symm ▸ x.property⟩ (by simp [hN])
  rw [(hasVFJacobianAt_iff _ _ _).mp hJ, map_one] at h
  exact WithZero.coe_injective (h.trans (mul_one _))

/-! ### Morphisms of `μRV[0]` and `μΓRV[0]` -/

/-- The morphism of `μRV[0]` given by a definable bijection that preserves the volume forms. -/
@[expose]
def MuRVObject.Hom.ofZero {U V : MuRVObject M₀ S 0} (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (F x).val))
    (hω : ∀ x, U.form x = V.form (F x)) : U.Hom V :=
  ⟨F, hF, ⟨∅, isRVSet_empty, rvDimLT_empty O 0, fun x _ => ⟨1,
      hasNormalizedJacobian_iff.mpr ⟨⟨x, rfl⟩, rfl⟩, by
        change U.form x = V.form (F x) * rvJacobian O _ _ 1
        rw [rvJacobian_eq_one, hω x]
        exact (mul_one (V.form (F x))).symm⟩⟩, fun x => by
      change unsignedValue O (U.form x) = unsignedValue O (V.form (F x)) * absGammaJacobian O _ _
      rw [absGammaJacobian_eq_one, hω x]
      exact (mul_one (unsignedValue O (V.form (F x)))).symm⟩

/-- **A morphism of `μRV[0]` preserves the volume forms** at every point. -/
theorem MuRVObject.Hom.form_eq_zero {U V : MuRVObject M₀ S 0} (F : U.Hom V) (x : U.carrier) :
    U.form x = V.form (F.toEquiv x) := by
  obtain ⟨B, -, hB, hx⟩ := F.generic
  rw [rvDimLT_iff] at hB
  obtain ⟨J, hJ, h⟩ := hx x (by simp [hB])
  rw [(hasNormalizedJacobian_iff.mp hJ).2, rvJacobian_eq_one] at h
  exact h.trans (mul_one (V.form (F.toEquiv x)))

/-- The morphism of `μΓRV[0]` given by a definable bijection that preserves the volume forms. -/
@[expose]
def MuGammaRVObject.Hom.ofZero {U V : MuGammaRVObject M₀ S 0} (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (F x).val))
    (hω : ∀ x, U.form x = V.form (F x)) : U.Hom V :=
  ⟨F, hF, ⟨∅, isRVSet_empty, rvDimLT_empty O 0, fun x _ => ⟨1,
      hasNormalizedJacobian_iff.mpr ⟨⟨x, rfl⟩, rfl⟩, by
        change (U.form x : WithZero (SignedValueGroup O)) =
          V.form (F x) * signedValue O hO.out (rvJacobian O _ _ 1)
        rw [rvJacobian_eq_one, map_one, hω x]
        exact (mul_one _).symm⟩⟩, fun x => by
      change (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
        ((V.form (F x)).2 : O.ValueGroupˣ) * absGammaJacobian O _ _
      rw [absGammaJacobian_eq_one, hω x]
      exact (mul_one _).symm⟩

/-- **A morphism of `μΓRV[0]` preserves the volume forms** at every point. -/
theorem MuGammaRVObject.Hom.form_eq_zero {U V : MuGammaRVObject M₀ S 0} (F : U.Hom V)
    (x : U.carrier) : U.form x = V.form (F.toEquiv x) := by
  obtain ⟨B, -, hB, hx⟩ := F.generic
  rw [rvDimLT_iff] at hB
  obtain ⟨J, hJ, h⟩ := hx x (by simp [hB])
  rw [(hasNormalizedJacobian_iff.mp hJ).2, rvJacobian_eq_one, map_one] at h
  exact WithZero.coe_injective (h.trans (mul_one _))

/-! ### The groupoids `μRV[0]` and `μΓRV[0]` -/

variable (S) in
/-- **Definition 3.10 in degree `0`, as a category**: an object of `μRV[0]`. The morphisms are the
morphisms `MuRVObject.Hom` of Definition 3.10. -/
structure MuRVZeroCat where
  /-- The object of `μRV[0]`. -/
  obj : MuRVObject M₀ S 0

/-- **`μRV[0]` is a groupoid**, with the composites and inverses of the definable bijections. -/
instance MuRVZeroCat.instGroupoid : Groupoid (MuRVZeroCat S) where
  Hom U V := U.obj.Hom V.obj
  id U := MuRVObject.Hom.ofZero (Equiv.refl _) (definable_identity_label M₀ S U.obj.definable)
    fun _ => rfl
  comp F G := MuRVObject.Hom.ofZero (F.toEquiv.trans G.toEquiv)
    (definable_rvGraph_comp F.toEquiv G.toEquiv F.definable G.definable)
    fun x => (F.form_eq_zero x).trans (G.form_eq_zero _)
  inv F := MuRVObject.Hom.ofZero F.toEquiv.symm (definable_rvGraph_inverse F.toEquiv F.definable)
    fun y => ((F.form_eq_zero (F.toEquiv.symm y)).trans
      (congrArg _ (F.toEquiv.apply_symm_apply y))).symm
  id_comp F := FormedSet.RVHom.ext_toEquiv (Equiv.refl_trans F.toEquiv)
  comp_id F := FormedSet.RVHom.ext_toEquiv (Equiv.trans_refl F.toEquiv)
  assoc F G H := FormedSet.RVHom.ext_toEquiv (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := FormedSet.RVHom.ext_toEquiv (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := FormedSet.RVHom.ext_toEquiv (Equiv.self_trans_symm F.toEquiv)

variable (S) in
/-- **Definition 3.10 in degree `0`, as a category**: an object of `μΓRV[0]`. The morphisms are
the morphisms `MuGammaRVObject.Hom` of Definition 3.10. -/
structure MuGammaRVZeroCat where
  /-- The object of `μΓRV[0]`. -/
  obj : MuGammaRVObject M₀ S 0

/-- **`μΓRV[0]` is a groupoid**, with the composites and inverses of the definable bijections. -/
instance MuGammaRVZeroCat.instGroupoid : Groupoid (MuGammaRVZeroCat S) where
  Hom U V := U.obj.Hom V.obj
  id U := MuGammaRVObject.Hom.ofZero (Equiv.refl _)
    (definable_identity_label M₀ S U.obj.definable) fun _ => rfl
  comp F G := MuGammaRVObject.Hom.ofZero (F.toEquiv.trans G.toEquiv)
    (definable_rvGraph_comp F.toEquiv G.toEquiv F.definable G.definable)
    fun x => (F.form_eq_zero x).trans (G.form_eq_zero _)
  inv F := MuGammaRVObject.Hom.ofZero F.toEquiv.symm
    (definable_rvGraph_inverse F.toEquiv F.definable)
    fun y => ((F.form_eq_zero (F.toEquiv.symm y)).trans
      (congrArg _ (F.toEquiv.apply_symm_apply y))).symm
  id_comp F := FormedSet.GammaHom.ext_toEquiv (Equiv.refl_trans F.toEquiv)
  comp_id F := FormedSet.GammaHom.ext_toEquiv (Equiv.trans_refl F.toEquiv)
  assoc F G H := FormedSet.GammaHom.ext_toEquiv (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := FormedSet.GammaHom.ext_toEquiv (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := FormedSet.GammaHom.ext_toEquiv (Equiv.self_trans_symm F.toEquiv)

/-- A morphism of `μRV[0]` is the morphism of Definition 3.10 that it is built from. -/
theorem MuRVZeroCat.hom_toEquiv {U V : MuRVZeroCat S} (F : U ⟶ V) :
    (F : U.obj.Hom V.obj).toEquiv = F.toEquiv :=
  rfl

/-! ### `μVF[0]`, `μΓVF[0]` and their quotients -/

section Quotients

variable [hI : Fact (MuVFInputs S)]

/-- **Every morphism of `μVF[0]` is invertible**: in degree `0`, `F ≫ F⁻¹` and `F⁻¹ ≫ F` are
congruent to, hence equal to, the identities. -/
instance MuVFObject.isGroupoid_zero : IsGroupoid (MuVFObject M₀ S 0) where
  all_isIso {A B} F := ⟨⟨F.symm hI.out,
    MuVFObject.Hom.ext' (congruent_iff_eq.mp (EssentialBijection.comp_symm
      hI.out.toVFDimensionInputs A.definable B.definable F.toEssential)),
    MuVFObject.Hom.ext' (congruent_iff_eq.mp (EssentialBijection.symm_comp
      hI.out.toVFDimensionInputs A.definable B.definable F.toEssential))⟩⟩

/-- **Every morphism of `μΓVF[0]` is invertible.** -/
instance MuGammaVFObject.isGroupoid_zero : IsGroupoid (MuGammaVFObject M₀ S 0) where
  all_isIso {A B} F := ⟨⟨F.symm hI.out,
    MuGammaVFObject.Hom.ext' (congruent_iff_eq.mp (EssentialBijection.comp_symm
      hI.out.toVFDimensionInputs A.definable B.definable F.toEssential)),
    MuGammaVFObject.Hom.ext' (congruent_iff_eq.mp (EssentialBijection.symm_comp
      hI.out.toVFDimensionInputs A.definable B.definable F.toEssential))⟩⟩

/-- In degree `0` the quotient functor `μVF[0] ⥤ μVF[0]/∼` is faithful, since `∼` is equality. -/
instance MuVFObject.faithful_quotientFunctor_zero :
    (CategoryTheory.Quotient.functor (muVFRel (S := S) (k := 0))).Faithful where
  map_injective {_ _} {F G} h := MuVFObject.Hom.ext'
    (congruent_iff_eq.mp ((MuVFObject.quotient_map_eq_iff F G).mp h))

/-- In degree `0` the quotient functor `μΓVF[0] ⥤ μΓVF[0]/∼` is faithful. -/
instance MuGammaVFObject.faithful_quotientFunctor_zero :
    (CategoryTheory.Quotient.functor (muGammaVFRel (S := S) (k := 0))).Faithful where
  map_injective {_ _} {F G} h := MuGammaVFObject.Hom.ext'
    (congruent_iff_eq.mp ((MuGammaVFObject.quotient_map_eq_iff F G).mp h))

/-- In degree `0` the quotient functor `μVF[0] ⥤ μVF[0]/∼` is an equivalence. -/
instance MuVFObject.isEquivalence_quotientFunctor_zero :
    (CategoryTheory.Quotient.functor (muVFRel (S := S) (k := 0))).IsEquivalence where

/-- In degree `0` the quotient functor `μΓVF[0] ⥤ μΓVF[0]/∼` is an equivalence. -/
instance MuGammaVFObject.isEquivalence_quotientFunctor_zero :
    (CategoryTheory.Quotient.functor (muGammaVFRel (S := S) (k := 0))).IsEquivalence where

variable (S) in
/-- **In degree `0`, `μVF[0]` is equivalent to its quotient `μVF[0]/∼`**, by the quotient
functor. -/
@[expose]
def muVFZeroQuotientEquivalence :
    MuVFObject M₀ S 0 ≌ CategoryTheory.Quotient (muVFRel (S := S) (k := 0)) :=
  (CategoryTheory.Quotient.functor _).asEquivalence

variable (S) in
/-- **In degree `0`, `μΓVF[0]` is equivalent to its quotient `μΓVF[0]/∼`**, by the quotient
functor. -/
@[expose]
def muGammaVFZeroQuotientEquivalence :
    MuGammaVFObject M₀ S 0 ≌ CategoryTheory.Quotient (muGammaVFRel (S := S) (k := 0)) :=
  (CategoryTheory.Quotient.functor _).asEquivalence

/-! ### `μRV[0] ≌ μVF[0]` -/

variable (S) in
/-- **The functor `μRV[0] ⥤ μVF[0]`**: a set in `RV₀` with a volume form is sent to the same set
without `VF`-coordinates (`MuRVObject.toVF0`), and a definable bijection to the same bijection. -/
@[expose]
def muRVZeroToVF : MuRVZeroCat S ⥤ MuVFObject M₀ S 0 where
  obj U := U.obj.toVF0
  map {U V} F := MuVFObject.Hom.ofZero
    (transferEquiv (rvPoint_mem_rvSet U.obj.carrier) (rvPoint_mem_rvSet V.obj.carrier) F.toEquiv)
    ((definableRelation_transferEquiv_iff _ _ F.toEquiv).mpr F.definable)
    fun a => by
      change U.obj.form _ = V.obj.form (rvEquiv (rvPoint_mem_rvSet V.obj.carrier)
        ((rvEquiv (rvPoint_mem_rvSet V.obj.carrier)).symm _))
      rw [Equiv.apply_symm_apply]
      exact F.form_eq_zero _
  map_id U := MuVFObject.Hom.ext' (essentialBijection_ext fun x _ _ => rvPoint_rv x)
  map_comp F G := MuVFObject.Hom.ext' (essentialBijection_ext fun _ _ _ => rfl)

variable (S) in
/-- **`μRV[0] ⥤ μVF[0]` is full and faithful**: the morphisms of `μVF[0]` between sets without
`VF`-coordinates are the definable bijections of their `RV`-parts that preserve the volume
forms. -/
@[expose]
def muRVZeroToVFFullyFaithful : (muRVZeroToVF S).FullyFaithful where
  preimage {U V} G := MuRVObject.Hom.ofZero
    (untransferEquiv (rvPoint_mem_rvSet U.obj.carrier) (rvPoint_mem_rvSet V.obj.carrier)
      G.toEssential.toEquivZero)
    ((definableRelation_transferEquiv_iff (rvPoint_mem_rvSet U.obj.carrier)
      (rvPoint_mem_rvSet V.obj.carrier) _).mp
        (G.toEssential.definable_toEquivZero.congr fun a b => by
          rw [transferEquiv_untransferEquiv]
          exact Iff.rfl))
    fun x => by
      have := G.form_eq_zero ((rvEquiv (rvPoint_mem_rvSet U.obj.carrier)).symm x)
      change U.obj.form (rvEquiv _ ((rvEquiv (rvPoint_mem_rvSet U.obj.carrier)).symm x)) = _
        at this
      rw [Equiv.apply_symm_apply] at this
      exact this
  map_preimage {U V} G := MuVFObject.Hom.ext' (essentialBijection_ext fun x hF hG => by
    have h := congrArg Subtype.val (DFunLike.congr_fun (transferEquiv_untransferEquiv
      (rvPoint_mem_rvSet U.obj.carrier) (rvPoint_mem_rvSet V.obj.carrier)
      G.toEssential.toEquivZero) ⟨x, hF⟩)
    exact h.trans (toEquivZero_apply_val G.toEssential ⟨x, hF⟩ hG))
  preimage_map {U V} F := FormedSet.RVHom.ext_toEquiv (by
    change untransferEquiv _ _ (EssentialBijection.ofEquivZero _ _ _ _).toEquivZero = F.toEquiv
    rw [toEquivZero_ofEquivZero, untransferEquiv_transferEquiv])

instance muRVZeroToVF.full : (muRVZeroToVF S).Full := (muRVZeroToVFFullyFaithful S).full

instance muRVZeroToVF.faithful : (muRVZeroToVF S).Faithful := (muRVZeroToVFFullyFaithful S).faithful

/-- **`μRV[0] ⥤ μVF[0]` is essentially surjective**: an object `A` of `μVF[0]` is isomorphic to
the image of the set of its `RV`-parts with the same volume form (`MuVFObject.toRV0`). -/
instance muRVZeroToVF.essSurj : (muRVZeroToVF S).EssSurj where
  mem_essImage A := ⟨⟨A.toRV0⟩, ⟨asIso
    ((MuVFObject.toRV0_toVF0_isomorphic A).some : (muRVZeroToVF S).obj ⟨A.toRV0⟩ ⟶ A)⟩⟩

instance muRVZeroToVF.isEquivalence : (muRVZeroToVF S).IsEquivalence where

variable (S) in
/-- **`μRV[0]` is equivalent to `μVF[0]`**, by the functor `muRVZeroToVF`. -/
@[expose]
def muRVZeroEquivalenceVF : MuRVZeroCat S ≌ MuVFObject M₀ S 0 :=
  (muRVZeroToVF S).asEquivalence

variable (S) in
/-- **Definition 3.6: `μRV[0]` is equivalent to `μVF[0]/∼`**, by the functor `muRVZeroToVF`
followed by the quotient functor. -/
@[expose]
def muRVZeroEquivalence :
    MuRVZeroCat S ≌ CategoryTheory.Quotient (muVFRel (S := S) (k := 0)) :=
  (muRVZeroEquivalenceVF S).trans (muVFZeroQuotientEquivalence S)

theorem muRVZeroEquivalenceVF_functor : (muRVZeroEquivalenceVF S).functor = muRVZeroToVF S :=
  rfl

theorem muRVZeroEquivalence_functor :
    (muRVZeroEquivalence S).functor =
      muRVZeroToVF S ⋙ CategoryTheory.Quotient.functor (muVFRel (S := S) (k := 0)) :=
  rfl

/-! ### `μΓRV[0] ≌ μΓVF[0]` -/

variable (S) in
/-- **The functor `μΓRV[0] ⥤ μΓVF[0]`**: a set in `RV₀` with a `Γ`-volume form is sent to the same
set without `VF`-coordinates (`MuGammaRVObject.toVF0`), and a definable bijection to the same
bijection. -/
@[expose]
def muGammaRVZeroToVF : MuGammaRVZeroCat S ⥤ MuGammaVFObject M₀ S 0 where
  obj U := U.obj.toVF0
  map {U V} F := MuGammaVFObject.Hom.ofZero
    (transferEquiv (rvPoint_mem_rvSet U.obj.carrier) (rvPoint_mem_rvSet V.obj.carrier) F.toEquiv)
    ((definableRelation_transferEquiv_iff _ _ F.toEquiv).mpr F.definable)
    fun a => by
      change U.obj.form _ = V.obj.form (rvEquiv (rvPoint_mem_rvSet V.obj.carrier)
        ((rvEquiv (rvPoint_mem_rvSet V.obj.carrier)).symm _))
      rw [Equiv.apply_symm_apply]
      exact F.form_eq_zero _
  map_id U := MuGammaVFObject.Hom.ext' (essentialBijection_ext fun x _ _ => rvPoint_rv x)
  map_comp F G := MuGammaVFObject.Hom.ext' (essentialBijection_ext fun _ _ _ => rfl)

variable (S) in
/-- **`μΓRV[0] ⥤ μΓVF[0]` is full and faithful.** -/
@[expose]
def muGammaRVZeroToVFFullyFaithful : (muGammaRVZeroToVF S).FullyFaithful where
  preimage {U V} G := MuGammaRVObject.Hom.ofZero
    (untransferEquiv (rvPoint_mem_rvSet U.obj.carrier) (rvPoint_mem_rvSet V.obj.carrier)
      G.toEssential.toEquivZero)
    ((definableRelation_transferEquiv_iff (rvPoint_mem_rvSet U.obj.carrier)
      (rvPoint_mem_rvSet V.obj.carrier) _).mp
        (G.toEssential.definable_toEquivZero.congr fun a b => by
          rw [transferEquiv_untransferEquiv]
          exact Iff.rfl))
    fun x => by
      have := G.form_eq_zero ((rvEquiv (rvPoint_mem_rvSet U.obj.carrier)).symm x)
      change U.obj.form (rvEquiv _ ((rvEquiv (rvPoint_mem_rvSet U.obj.carrier)).symm x)) = _
        at this
      rw [Equiv.apply_symm_apply] at this
      exact this
  map_preimage {U V} G := MuGammaVFObject.Hom.ext' (essentialBijection_ext fun x hF hG => by
    have h := congrArg Subtype.val (DFunLike.congr_fun (transferEquiv_untransferEquiv
      (rvPoint_mem_rvSet U.obj.carrier) (rvPoint_mem_rvSet V.obj.carrier)
      G.toEssential.toEquivZero) ⟨x, hF⟩)
    exact h.trans (toEquivZero_apply_val G.toEssential ⟨x, hF⟩ hG))
  preimage_map {U V} F := FormedSet.GammaHom.ext_toEquiv (by
    change untransferEquiv _ _ (EssentialBijection.ofEquivZero _ _ _ _).toEquivZero = F.toEquiv
    rw [toEquivZero_ofEquivZero, untransferEquiv_transferEquiv])

instance muGammaRVZeroToVF.full : (muGammaRVZeroToVF S).Full :=
  (muGammaRVZeroToVFFullyFaithful S).full

instance muGammaRVZeroToVF.faithful : (muGammaRVZeroToVF S).Faithful :=
  (muGammaRVZeroToVFFullyFaithful S).faithful

/-- **`μΓRV[0] ⥤ μΓVF[0]` is essentially surjective.** -/
instance muGammaRVZeroToVF.essSurj : (muGammaRVZeroToVF S).EssSurj where
  mem_essImage A := ⟨⟨A.toRV0⟩, ⟨asIso
    ((MuGammaVFObject.toRV0_toVF0_isomorphic A).some :
      (muGammaRVZeroToVF S).obj ⟨A.toRV0⟩ ⟶ A)⟩⟩

instance muGammaRVZeroToVF.isEquivalence :
    (muGammaRVZeroToVF S).IsEquivalence where

variable (S) in
/-- **`μΓRV[0]` is equivalent to `μΓVF[0]`**, by the functor `muGammaRVZeroToVF`. -/
@[expose]
def muGammaRVZeroEquivalenceVF : MuGammaRVZeroCat S ≌ MuGammaVFObject M₀ S 0 :=
  (muGammaRVZeroToVF S).asEquivalence

variable (S) in
/-- **Definition 3.6: `μΓRV[0]` is equivalent to `μΓVF[0]/∼`**, by the functor
`muGammaRVZeroToVF` followed by the quotient functor. -/
@[expose]
def muGammaRVZeroEquivalence :
    MuGammaRVZeroCat S ≌ CategoryTheory.Quotient (muGammaVFRel (S := S) (k := 0)) :=
  (muGammaRVZeroEquivalenceVF S).trans (muGammaVFZeroQuotientEquivalence S)

theorem muGammaRVZeroEquivalenceVF_functor :
    (muGammaRVZeroEquivalenceVF S).functor = muGammaRVZeroToVF S :=
  rfl

theorem muGammaRVZeroEquivalence_functor :
    (muGammaRVZeroEquivalence S).functor =
      muGammaRVZeroToVF S ⋙ CategoryTheory.Quotient.functor (muGammaVFRel (S := S) (k := 0)) :=
  rfl

end Quotients

end Canonical

end IntegrationTCVF.Section3
