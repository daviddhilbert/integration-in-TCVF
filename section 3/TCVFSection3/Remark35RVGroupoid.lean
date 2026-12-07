module

public import TCVFSection3.RVHomClosure
public import TCVFSection3.DegreeZeroFormed
public import TCVFSection3.PlainSubcategories

/-!
# Remark 3.5 for `μRV[k]` and `μΓRV[k]` · The groupoids

The morphisms of `μRV[k]` and `μΓRV[k]` (Definition 3.10) are definable bijections defined at
every point; all their fields but the bijection are propositions, so two morphisms with the same
bijection are equal (`FormedSet.RVHom.ext_toEquiv`, `FormedSet.GammaHom.ext_toEquiv`). No quotient
is needed: the category laws are the laws of bijections, and Remark 3.5 for these categories says
that identities, composites and inverses of morphisms are morphisms.

* The identity of total weights in `|Γ|` composes and inverts since the `|Γ|`-Jacobian is a
  cocycle (`absGammaJacobian_mul_absGammaJacobian`, `absGammaJacobian_swap`).
* The Jacobian condition is closed under identities, composites and inverses
  (`GenericJacobian.refl`, `GenericJacobian.trans`, `GenericJacobian.symm`, module `RVHomClosure`),
  with the algebra of `jcb_RV` (`rvJacobian_mul_rvJacobian`, `rvJacobian_swap_inv`), read through
  `vrv` for `μΓRV`.

The inputs, those of Remark 3.9 (`exists_rvCorrespondence_differentiable_pieces`), are bundled as
`MuRVInputs`. With them `μRV[k]` and `μΓRV[k]` are groupoids (`MuRVCat`, `MuGammaRVCat`), whose
isomorphisms are those of Definition 3.10 (`MuRVCat.nonempty_iso_iff`,
`MuGammaRVCat.nonempty_iso_iff`), and so are their full subcategories: `μRES[k]` and `μΓRES[k]`
(Definition 3.10), `volRV[k]`, `volΓRV[k]`, `volRES[k]` and `volΓRES[k]` (Definition 3.11), and the
doubly bounded `μRV^db[k]` and `μΓRV^db[k]` (Definition 3.26).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open CategoryTheory


universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {J : Language.{u, u}} [J.Structure K] [J.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (S : SortedSubstructure (canonicalStructure (L := J) O hO.out P))

/-- **The inputs of Remark 3.9**, under which the morphisms of `μRV[k]` and `μΓRV[k]` compose and
invert: the projection laws of `RV`-dimension, saturation over the base, the generic smoothness
of maps of residue torsors, the induced structure on the residue field and its unary calculus, its
quantifier elimination, and a section of the values separating the residue field from the value
group. -/
structure MuRVInputs : Prop where
  laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P)
  sat : RVCountableSaturation S
  tsmooth : TorsorGenericSmoothness O (canonicalStructure (L := J) O hO.out P)
  induced : HasInducedResidueDefinability O (canonicalStructure (L := J) O hO.out P)
  pure : ResidueUnaryCalculus (L := J) O
  hres : ResidueFieldQE O J
  separate : ∃ T : RVValueSection O, ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D}

variable {S}

/-! ### Algebra of the volume forms -/

section Algebra

omit [LinearOrder K] [IsStrictOrderedRing K]

/-- `jcb_RV` at a pair with nonzero coordinates and a nonzero normalized Jacobian is nonzero. -/
theorem rvJacobian_ne_zero {k : ℕ} {u v : Fin k → RV0 O} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    {Jc : Residue O} (hJ : Jc ≠ 0) : rvJacobian O u v Jc ≠ 0 := by
  have hpu : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hpv : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv i
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (G₀ := RV0 O) hpu) hpv) (residueRV_ne_zero hJ)

/-- `|jcb_Γ|` at a pair with nonzero coordinates is nonzero. -/
theorem absGammaJacobian_ne_zero {k : ℕ} {u v : Fin k → RV0 O} (hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, v i ≠ 0) : absGammaJacobian O u v ≠ 0 := by
  have hpu : ∏ i, unsignedValue O (u i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (hu i)
  have hpv : ∏ i, unsignedValue O (v i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => unsignedValue_ne_zero O (hv i)
  exact mul_ne_zero (inv_ne_zero hpu) hpv

/-- The identity of total weights composes, in any commutative group with zero. -/
theorem weight_trans {G₀ : Type*} [CommGroupWithZero G₀] {a b c r₁ r₂ r₃ : G₀}
    (h₁ : a = b * r₁) (h₂ : b = c * r₂) (h : r₁ * r₂ = r₃) : a = c * r₃ := by
  rw [h₁, h₂, ← h, mul_assoc, mul_comm r₂ r₁]

/-- The identity of total weights inverts, in any commutative group with zero. -/
theorem weight_symm {G₀ : Type*} [CommGroupWithZero G₀] {a b r : G₀} (h : a = b * r)
    (hr : r ≠ 0) : b = a * r⁻¹ := by
  rw [h, mul_assoc, mul_inv_cancel₀ hr, mul_one]

end Algebra

/-! ### Morphisms of `μRV[k]` -/

section MuRV

variable {k : ℕ}

/-- **The identity** of an object of `μRV[k]` is a morphism. -/
@[expose]
def MuRVObject.Hom.refl (h : MuRVInputs S) (U : MuRVObject M₀ S k) : MuRVObject.Hom U U where
  toEquiv := Equiv.refl _
  definable := definable_identity_label M₀ S U.definable
  generic := GenericJacobian.refl h.laws h.sat U.toRVObject fun (x : U.data.carrier) => by
    change U.data.form x = U.data.form x * rvJacobian O (U.data.label x) (U.data.label x) 1
    rw [rvJacobian_self_one (U.data.label x) (label_ne_zero U.toRVObject x), mul_one (M := RV0 O)]
  everywhere x := by
    change unsignedValue O (U.data.form x) =
      unsignedValue O (U.data.form x) * absGammaJacobian O (U.data.label x) (U.data.label x)
    rw [absGammaJacobian_self (U.data.label x) (label_ne_zero U.toRVObject x), mul_one]

/-- **The composite** of two morphisms of `μRV[k]` is a morphism. -/
@[expose]
def MuRVObject.Hom.trans (h : MuRVInputs S) {U V W : MuRVObject M₀ S k} (F : MuRVObject.Hom U V)
    (G : MuRVObject.Hom V W) : MuRVObject.Hom U W where
  toEquiv := F.toEquiv.trans G.toEquiv
  definable := definable_rvGraph_comp F.toEquiv G.toEquiv F.definable G.definable
  generic := by
    obtain ⟨T, hT⟩ := h.separate
    refine GenericJacobian.trans h.laws h.sat h.tsmooth T hT h.induced h.pure h.hres
      (U := U.toRVObject) (V := V.toRVObject) (W := W.toRVObject) F.definable G.definable
      F.generic G.generic fun (x : U.data.carrier) J₁ J₂ h₁ h₂ => ?_
    change U.data.form x = W.data.form (G.toEquiv (F.toEquiv x)) *
      rvJacobian O (U.data.label x) (W.data.label (G.toEquiv (F.toEquiv x))) (J₂ * J₁)
    exact weight_trans (G₀ := RV0 O) h₁ h₂ (rvJacobian_mul_rvJacobian _ _ _
      (label_ne_zero V.toRVObject (F.toEquiv x)) J₁ J₂)
  everywhere x := weight_trans (G₀ := O.ValueGroup) (F.everywhere x) (G.everywhere (F.toEquiv x))
    (absGammaJacobian_mul_absGammaJacobian _ _ _ (label_ne_zero V.toRVObject (F.toEquiv x)))

/-- **The inverse** of a morphism of `μRV[k]` is a morphism. -/
@[expose]
def MuRVObject.Hom.symm (h : MuRVInputs S) {U V : MuRVObject M₀ S k} (F : MuRVObject.Hom U V) :
    MuRVObject.Hom V U where
  toEquiv := F.toEquiv.symm
  definable := definable_rvGraph_inverse F.toEquiv F.definable
  generic := by
    obtain ⟨T, hT⟩ := h.separate
    refine GenericJacobian.symm h.laws h.sat h.tsmooth T hT h.induced h.pure h.hres
      (U := U.toRVObject) (V := V.toRVObject) F.definable F.generic fun (x : U.data.carrier) Jc hJ hx => ?_
    change V.data.form (F.toEquiv x) = U.data.form (F.toEquiv.symm (F.toEquiv x)) *
      rvJacobian O (V.data.label (F.toEquiv x)) (U.data.label (F.toEquiv.symm (F.toEquiv x))) Jc⁻¹
    rw [Equiv.symm_apply_apply, rvJacobian_swap_inv]
    exact weight_symm (G₀ := RV0 O) hx (rvJacobian_ne_zero (label_ne_zero U.toRVObject x)
      (label_ne_zero V.toRVObject _) hJ)
  everywhere y := by
    have hx := F.everywhere (F.toEquiv.symm y)
    rw [Equiv.apply_symm_apply] at hx
    change unsignedValue O (V.data.form y) = unsignedValue O (U.data.form (F.toEquiv.symm y)) *
      absGammaJacobian O (V.data.label y) (U.data.label (F.toEquiv.symm y))
    rw [absGammaJacobian_swap]
    exact weight_symm (G₀ := O.ValueGroup) hx (absGammaJacobian_ne_zero (label_ne_zero U.toRVObject _)
      (label_ne_zero V.toRVObject y))

end MuRV

/-! ### Morphisms of `μΓRV[k]` -/

section MuGammaRV

variable {k : ℕ}

/-- **The identity** of an object of `μΓRV[k]` is a morphism. -/
@[expose]
def MuGammaRVObject.Hom.refl (h : MuRVInputs S) (U : MuGammaRVObject M₀ S k) :
    MuGammaRVObject.Hom U U where
  toEquiv := Equiv.refl _
  definable := definable_identity_label M₀ S U.definable
  generic := GenericJacobian.refl h.laws h.sat U.toRVObject fun (x : U.data.carrier) => by
    change (U.data.form x : WithZero (SignedValueGroup O)) =
      U.data.form x * signedValue O hO.out (rvJacobian O (U.data.label x) (U.data.label x) 1)
    rw [rvJacobian_self_one (U.data.label x) (label_ne_zero U.toRVObject x), map_one, mul_one]
  everywhere x := by
    change (((U.data.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((U.data.form x).2 : O.ValueGroupˣ) * absGammaJacobian O (U.data.label x) (U.data.label x)
    rw [absGammaJacobian_self (U.data.label x) (label_ne_zero U.toRVObject x), mul_one]

/-- **The composite** of two morphisms of `μΓRV[k]` is a morphism. -/
@[expose]
def MuGammaRVObject.Hom.trans (h : MuRVInputs S) {U V W : MuGammaRVObject M₀ S k}
    (F : MuGammaRVObject.Hom U V) (G : MuGammaRVObject.Hom V W) : MuGammaRVObject.Hom U W where
  toEquiv := F.toEquiv.trans G.toEquiv
  definable := definable_rvGraph_comp F.toEquiv G.toEquiv F.definable G.definable
  generic := by
    obtain ⟨T, hT⟩ := h.separate
    refine GenericJacobian.trans h.laws h.sat h.tsmooth T hT h.induced h.pure h.hres
      (U := U.toRVObject) (V := V.toRVObject) (W := W.toRVObject) F.definable G.definable
      F.generic G.generic fun (x : U.data.carrier) J₁ J₂ h₁ h₂ => ?_
    change (U.data.form x : WithZero (SignedValueGroup O)) =
      W.data.form (G.toEquiv (F.toEquiv x)) * signedValue O hO.out
        (rvJacobian O (U.data.label x) (W.data.label (G.toEquiv (F.toEquiv x))) (J₂ * J₁))
    refine weight_trans (G₀ := WithZero (SignedValueGroup O)) h₁ h₂ ?_
    rw [← map_mul]
    exact congrArg (signedValue O hO.out) (rvJacobian_mul_rvJacobian (U.data.label x)
      (V.data.label (F.toEquiv x)) (W.data.label (G.toEquiv (F.toEquiv x)))
      (label_ne_zero V.toRVObject (F.toEquiv x)) J₁ J₂)
  everywhere x := weight_trans (G₀ := O.ValueGroup) (F.everywhere x) (G.everywhere (F.toEquiv x))
    (absGammaJacobian_mul_absGammaJacobian _ _ _ (label_ne_zero V.toRVObject (F.toEquiv x)))

/-- **The inverse** of a morphism of `μΓRV[k]` is a morphism. -/
@[expose]
def MuGammaRVObject.Hom.symm (h : MuRVInputs S) {U V : MuGammaRVObject M₀ S k}
    (F : MuGammaRVObject.Hom U V) : MuGammaRVObject.Hom V U where
  toEquiv := F.toEquiv.symm
  definable := definable_rvGraph_inverse F.toEquiv F.definable
  generic := by
    obtain ⟨T, hT⟩ := h.separate
    refine GenericJacobian.symm h.laws h.sat h.tsmooth T hT h.induced h.pure h.hres
      (U := U.toRVObject) (V := V.toRVObject) F.definable F.generic fun (x : U.data.carrier) Jc hJ hx => ?_
    change (V.data.form (F.toEquiv x) : WithZero (SignedValueGroup O)) =
      U.data.form (F.toEquiv.symm (F.toEquiv x)) * signedValue O hO.out
        (rvJacobian O (V.data.label (F.toEquiv x))
          (U.data.label (F.toEquiv.symm (F.toEquiv x))) Jc⁻¹)
    rw [Equiv.symm_apply_apply, rvJacobian_swap_inv, signedValue_inv O hO.out]
    have hr : rvJacobian O (U.data.label x) (V.data.label (F.toEquiv x)) Jc ≠ 0 :=
      rvJacobian_ne_zero (label_ne_zero U.toRVObject x) (label_ne_zero V.toRVObject (F.toEquiv x)) hJ
    have h1 : signedValue O hO.out (rvJacobian O (U.data.label x) (V.data.label (F.toEquiv x)) Jc) *
        signedValue O hO.out (rvJacobian O (U.data.label x) (V.data.label (F.toEquiv x)) Jc)⁻¹ =
          1 := by
      rw [← map_mul, mul_inv_cancel₀ (G₀ := RV0 O) hr, map_one]
    exact weight_symm (G₀ := WithZero (SignedValueGroup O)) hx (left_ne_zero_of_mul_eq_one h1)
  everywhere y := by
    have hx := F.everywhere (F.toEquiv.symm y)
    rw [Equiv.apply_symm_apply] at hx
    change (((V.data.form y).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((U.data.form (F.toEquiv.symm y)).2 : O.ValueGroupˣ) *
        absGammaJacobian O (V.data.label y) (U.data.label (F.toEquiv.symm y))
    rw [absGammaJacobian_swap]
    exact weight_symm (G₀ := O.ValueGroup) hx (absGammaJacobian_ne_zero (label_ne_zero U.toRVObject _)
      (label_ne_zero V.toRVObject y))

end MuGammaRV

/-! ### The groupoids -/

variable (S) in
/-- **Definition 3.10**, as a category: an object of `μRV[k]` (`MuRVObject`). -/
structure MuRVCat (k : ℕ) where
  /-- The object of `μRV[k]`. -/
  obj : MuRVObject M₀ S k

variable (S) in
/-- **Definition 3.10**, as a category: an object of `μΓRV[k]` (`MuGammaRVObject`). -/
structure MuGammaRVCat (k : ℕ) where
  /-- The object of `μΓRV[k]`. -/
  obj : MuGammaRVObject M₀ S k

section Groupoids

variable [hin : Fact (MuRVInputs S)] {k : ℕ}

/-- **Remark 3.5 for `μRV[k]`: it is a groupoid**, with the identities, composites and inverses of
the morphisms of Definition 3.10. The category laws are those of bijections. -/
instance MuRVCat.instGroupoid : Groupoid (MuRVCat S k) where
  Hom U V := MuRVObject.Hom U.obj V.obj
  id U := MuRVObject.Hom.refl hin.out U.obj
  comp F G := MuRVObject.Hom.trans hin.out F G
  inv F := MuRVObject.Hom.symm hin.out F
  id_comp F := FormedSet.RVHom.ext_toEquiv (Equiv.refl_trans F.toEquiv)
  comp_id F := FormedSet.RVHom.ext_toEquiv (Equiv.trans_refl F.toEquiv)
  assoc F G H := FormedSet.RVHom.ext_toEquiv (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := FormedSet.RVHom.ext_toEquiv (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := FormedSet.RVHom.ext_toEquiv (Equiv.self_trans_symm F.toEquiv)

/-- Two objects are isomorphic in the groupoid `μRV[k]` exactly when they are isomorphic in the
sense of Definition 3.10. -/
theorem MuRVCat.nonempty_iso_iff (U V : MuRVCat S k) :
    Nonempty (U ≅ V) ↔ MuRVObject.Isomorphic U.obj V.obj := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom⟩
  · rintro ⟨e⟩
    exact ⟨(Groupoid.isoEquivHom U V).symm e⟩

/-- **Remark 3.5 for `μΓRV[k]`: it is a groupoid**, with the identities, composites and inverses
of the morphisms of Definition 3.10. The category laws are those of bijections. -/
instance MuGammaRVCat.instGroupoid : Groupoid (MuGammaRVCat S k) where
  Hom U V := MuGammaRVObject.Hom U.obj V.obj
  id U := MuGammaRVObject.Hom.refl hin.out U.obj
  comp F G := MuGammaRVObject.Hom.trans hin.out F G
  inv F := MuGammaRVObject.Hom.symm hin.out F
  id_comp F := FormedSet.GammaHom.ext_toEquiv (Equiv.refl_trans F.toEquiv)
  comp_id F := FormedSet.GammaHom.ext_toEquiv (Equiv.trans_refl F.toEquiv)
  assoc F G H := FormedSet.GammaHom.ext_toEquiv (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := FormedSet.GammaHom.ext_toEquiv (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := FormedSet.GammaHom.ext_toEquiv (Equiv.self_trans_symm F.toEquiv)

/-- Two objects are isomorphic in the groupoid `μΓRV[k]` exactly when they are isomorphic in the
sense of Definition 3.10. -/
theorem MuGammaRVCat.nonempty_iso_iff (U V : MuGammaRVCat S k) :
    Nonempty (U ≅ V) ↔ MuGammaRVObject.Isomorphic U.obj V.obj := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom⟩
  · rintro ⟨e⟩
    exact ⟨(Groupoid.isoEquivHom U V).symm e⟩

/-! ### Full subcategories -/

variable (S) in
/-- The objects of `μRES[k]` (Definition 3.10) among those of the ambient groupoid: the objects with finitely many signed values. -/
def MuRVCat.residue (k : ℕ) : ObjectProperty (MuRVCat S k) :=
  fun U => U.obj.IsResidue

variable (S) in
/-- `μRES[k]` (Definition 3.10), the full subcategory of the objects with finitely many signed values. -/
abbrev MuRESCat (k : ℕ) := (MuRVCat.residue S k).FullSubcategory

/-- **Remark 3.5 for `μRES[k]` (Definition 3.10): it is a groupoid**, as a full subcategory of a groupoid. -/
instance MuRESCat.instGroupoid {k : ℕ} : Groupoid (MuRESCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `μRES[k]` (Definition 3.10) exactly when they are in the sense of
Definition 3.10. -/
theorem MuRESCat.nonempty_iso_iff {k : ℕ} (U V : MuRESCat S k) :
    Nonempty (U ≅ V) ↔ MuRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuRVCat.residue S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuRVCat.nonempty_iso_iff _ _)

variable (S) in
/-- The objects of `volRV[k]` (Definition 3.11) among those of the ambient groupoid: the objects with the volume form `1`. -/
def MuRVCat.unitForm (k : ℕ) : ObjectProperty (MuRVCat S k) :=
  fun U => U.obj.HasUnitForm

variable (S) in
/-- `volRV[k]` (Definition 3.11), the full subcategory of the objects with the volume form `1`. -/
abbrev VolRVCat (k : ℕ) := (MuRVCat.unitForm S k).FullSubcategory

/-- **Remark 3.5 for `volRV[k]` (Definition 3.11): it is a groupoid**, as a full subcategory of a groupoid. -/
instance VolRVCat.instGroupoid {k : ℕ} : Groupoid (VolRVCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `volRV[k]` (Definition 3.11) exactly when they are in the sense of
Definition 3.10. -/
theorem VolRVCat.nonempty_iso_iff {k : ℕ} (U V : VolRVCat S k) :
    Nonempty (U ≅ V) ↔ MuRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuRVCat.unitForm S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuRVCat.nonempty_iso_iff _ _)

variable (S) in
/-- The objects of `volRES[k]` (Definition 3.11) among those of the ambient groupoid: the residue objects with the volume form `1`. -/
def MuRVCat.residueUnitForm (k : ℕ) : ObjectProperty (MuRVCat S k) :=
  fun U => U.obj.IsResidue ∧ U.obj.HasUnitForm

variable (S) in
/-- `volRES[k]` (Definition 3.11), the full subcategory of the residue objects with the volume form `1`. -/
abbrev VolRESCat (k : ℕ) := (MuRVCat.residueUnitForm S k).FullSubcategory

/-- **Remark 3.5 for `volRES[k]` (Definition 3.11): it is a groupoid**, as a full subcategory of a groupoid. -/
instance VolRESCat.instGroupoid {k : ℕ} : Groupoid (VolRESCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `volRES[k]` (Definition 3.11) exactly when they are in the sense of
Definition 3.10. -/
theorem VolRESCat.nonempty_iso_iff {k : ℕ} (U V : VolRESCat S k) :
    Nonempty (U ≅ V) ↔ MuRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuRVCat.residueUnitForm S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuRVCat.nonempty_iso_iff _ _)

variable (S) in
/-- The objects of `μRV^db[k]` (Definition 3.26) among those of the ambient groupoid: the doubly bounded objects. -/
def MuRVCat.doublyBounded (k : ℕ) : ObjectProperty (MuRVCat S k) :=
  fun U => U.obj.IsDoublyBounded

variable (S) in
/-- `μRV^db[k]` (Definition 3.26), the full subcategory of the doubly bounded objects. -/
abbrev MuRVdbCat (k : ℕ) := (MuRVCat.doublyBounded S k).FullSubcategory

/-- **Remark 3.5 for `μRV^db[k]` (Definition 3.26): it is a groupoid**, as a full subcategory of a groupoid. -/
instance MuRVdbCat.instGroupoid {k : ℕ} : Groupoid (MuRVdbCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `μRV^db[k]` (Definition 3.26) exactly when they are in the sense of
Definition 3.10. -/
theorem MuRVdbCat.nonempty_iso_iff {k : ℕ} (U V : MuRVdbCat S k) :
    Nonempty (U ≅ V) ↔ MuRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuRVCat.doublyBounded S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuRVCat.nonempty_iso_iff _ _)

variable (S) in
/-- The objects of `μΓRES[k]` (Definition 3.10) among those of the ambient groupoid: the objects with finitely many signed values. -/
def MuGammaRVCat.residue (k : ℕ) : ObjectProperty (MuGammaRVCat S k) :=
  fun U => U.obj.IsResidue

variable (S) in
/-- `μΓRES[k]` (Definition 3.10), the full subcategory of the objects with finitely many signed values. -/
abbrev MuGammaRESCat (k : ℕ) := (MuGammaRVCat.residue S k).FullSubcategory

/-- **Remark 3.5 for `μΓRES[k]` (Definition 3.10): it is a groupoid**, as a full subcategory of a groupoid. -/
instance MuGammaRESCat.instGroupoid {k : ℕ} : Groupoid (MuGammaRESCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuGammaRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `μΓRES[k]` (Definition 3.10) exactly when they are in the sense of
Definition 3.10. -/
theorem MuGammaRESCat.nonempty_iso_iff {k : ℕ} (U V : MuGammaRESCat S k) :
    Nonempty (U ≅ V) ↔ MuGammaRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuGammaRVCat.residue S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuGammaRVCat.nonempty_iso_iff _ _)

variable (S) in
/-- The objects of `volΓRV[k]` (Definition 3.11) among those of the ambient groupoid: the objects with the volume form `1`. -/
def MuGammaRVCat.unitForm (k : ℕ) : ObjectProperty (MuGammaRVCat S k) :=
  fun U => U.obj.HasUnitForm

variable (S) in
/-- `volΓRV[k]` (Definition 3.11), the full subcategory of the objects with the volume form `1`. -/
abbrev VolGammaRVCat (k : ℕ) := (MuGammaRVCat.unitForm S k).FullSubcategory

/-- **Remark 3.5 for `volΓRV[k]` (Definition 3.11): it is a groupoid**, as a full subcategory of a groupoid. -/
instance VolGammaRVCat.instGroupoid {k : ℕ} : Groupoid (VolGammaRVCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuGammaRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `volΓRV[k]` (Definition 3.11) exactly when they are in the sense of
Definition 3.10. -/
theorem VolGammaRVCat.nonempty_iso_iff {k : ℕ} (U V : VolGammaRVCat S k) :
    Nonempty (U ≅ V) ↔ MuGammaRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuGammaRVCat.unitForm S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuGammaRVCat.nonempty_iso_iff _ _)

variable (S) in
/-- The objects of `volΓRES[k]` (Definition 3.11) among those of the ambient groupoid: the residue objects with the volume form `1`. -/
def MuGammaRVCat.residueUnitForm (k : ℕ) : ObjectProperty (MuGammaRVCat S k) :=
  fun U => U.obj.IsResidue ∧ U.obj.HasUnitForm

variable (S) in
/-- `volΓRES[k]` (Definition 3.11), the full subcategory of the residue objects with the volume form `1`. -/
abbrev VolGammaRESCat (k : ℕ) := (MuGammaRVCat.residueUnitForm S k).FullSubcategory

/-- **Remark 3.5 for `volΓRES[k]` (Definition 3.11): it is a groupoid**, as a full subcategory of a groupoid. -/
instance VolGammaRESCat.instGroupoid {k : ℕ} : Groupoid (VolGammaRESCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuGammaRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `volΓRES[k]` (Definition 3.11) exactly when they are in the sense of
Definition 3.10. -/
theorem VolGammaRESCat.nonempty_iso_iff {k : ℕ} (U V : VolGammaRESCat S k) :
    Nonempty (U ≅ V) ↔ MuGammaRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuGammaRVCat.residueUnitForm S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuGammaRVCat.nonempty_iso_iff _ _)

variable (S) in
/-- The objects of `μΓRV^db[k]` (Definition 3.26) among those of the ambient groupoid: the doubly bounded objects. -/
def MuGammaRVCat.doublyBounded (k : ℕ) : ObjectProperty (MuGammaRVCat S k) :=
  fun U => U.obj.IsDoublyBounded

variable (S) in
/-- `μΓRV^db[k]` (Definition 3.26), the full subcategory of the doubly bounded objects. -/
abbrev MuGammaRVdbCat (k : ℕ) := (MuGammaRVCat.doublyBounded S k).FullSubcategory

/-- **Remark 3.5 for `μΓRV^db[k]` (Definition 3.26): it is a groupoid**, as a full subcategory of a groupoid. -/
instance MuGammaRVdbCat.instGroupoid {k : ℕ} : Groupoid (MuGammaRVdbCat S k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuGammaRVCat S k) ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `μΓRV^db[k]` (Definition 3.26) exactly when they are in the sense of
Definition 3.10. -/
theorem MuGammaRVdbCat.nonempty_iso_iff {k : ℕ} (U V : MuGammaRVdbCat S k) :
    Nonempty (U ≅ V) ↔ MuGammaRVObject.Isomorphic U.obj.obj V.obj.obj :=
  ((MuGammaRVCat.doublyBounded S k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuGammaRVCat.nonempty_iso_iff _ _)

end Groupoids

end IntegrationTCVF.Section3
