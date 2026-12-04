module

public import TCVFSection3.ZeroPatterns
public import TCVFSection3.RVCategories
public import TCVFSection3.VFCategories
public import Section5.LiftFieldObjects
public import Section5.CanonicalUnconditionalIntegration
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import all Section4.Objects
import all Section2.DimensionFormulas

/-!
# Definitions 3.3 and 3.6 · The categories `VF[k]` and `RV[k]`, and their degree `0`

`VF[k]` (Definition 3.3) has the first paper's `FieldObject`s as objects and the definable
bijections between their sets as morphisms; `RV[k]` (Definition 3.6) has the first paper's
`RVObject`s as objects and, again, the definable bijections between the sets as morphisms, with no
condition on the labels. Both are Mathlib groupoids here (`VFCat`, `RVCat`); two objects are
isomorphic in them exactly when they are in the sense of the first paper
(`VFCat.nonempty_iso_iff`, `RVCat.nonempty_iso_iff`).

**Volume forms.** In degree `0` there are no `VF`-coordinates in `μVF[0]` and `μΓVF[0]`, the only
set of dimension less than `0` is empty (`DegreeZero.vfDimLT_iff`, `DegreeZero.rvDimLT_iff`) and
all Jacobians are `1`. So an isomorphism of `μVF[0]`, `μΓVF[0]`, `μRV[0]` or `μΓRV[0]` is a
definable bijection that preserves the volume forms (`MuVFObject.isomorphic_zero_iff`,
`MuGammaVFObject.isomorphic_zero_iff`, `MuRVObject.isomorphic_zero_iff`,
`MuGammaRVObject.isomorphic_zero_iff`), and an object of `μVF[0]` is a finite definable set in
`RV₀` with a volume form. The object maps `MuVFObject.toRV0` and `MuRVObject.toVF0` (and their `Γ`
versions) preserve and reflect isomorphisms, are inverse to each other up to isomorphism, and
induce bijections of the isomorphism classes (`muVFZeroEquiv`, `muGammaVFZeroEquiv`).

**Without volume forms.** The inclusion `RV[0] → VF[0]`, an `RV`-set seen as a set without
`VF`-coordinates, is the first paper's lift `𝕃` in degree `0` (`rvToVFZero`, with objects
`liftFieldObject`). It is full and faithful (`rvToVFZeroFullyFaithful`).

* Every object of `VF[0]` without `VF`-coordinates is in its essential image
  (`rvToVFZero_essImage_of_vfArity_eq_zero`), so `RV[0]` is equivalent to the full subcategory
  of these objects (`rvZeroEquivalence`).
* Over a base of the first paper's main theorem (`FixedBaseUnconditionalIntegration`, whose
  field `leastFieldArity` is the first paper's Lemma 2.26; in `VF`-dimension `0` it gives a
  definable injection into a set without `VF`-coordinates), every object of `VF[0]` with a
  finite set is in the essential image (`rvToVFZero_essImage_of_finite`), so `RV[0]` is equivalent
  to the full subcategory of the objects of `VF[0]` with a finite set (`rvZeroEquivalenceFinite`).
* Over such a base and with unary weak o-minimality in `RV` (`UnaryRVWeakOMinimal`, as in the
  first paper), every object of `VF[0]` has a finite set (`VFCat.finite_carrier`, by the first
  paper's Lemma 4.2, `FixedBaseUnconditionalIntegration.rvFiberDimension`), so `RV[0]` is
  equivalent to `VF[0]` (`rvZeroEquivalenceFull`).

For the volume forms the statements above are about objects and isomorphisms: the categories
`μVF[0]`, `μΓVF[0]`, `μRV[0]`, `μΓRV[0]` are compared through their isomorphism classes.

The bridge between sets `A ⊆ VF^0 × RV₀^r` and sets `D ⊆ RV₀^r` is the bijection `A ≃ D` of a set
with its `RV`-parts (`DegreeZero.rvEquiv`); a bijection `D ≃ D'` has a definable graph exactly when
the corresponding bijection `A ≃ B` does (`DegreeZero.definableRelation_transferEquiv_iff`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open CategoryTheory

attribute [local instance] Preorder.topology

set_option backward.isDefEq.respectTransparency false

section Main

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### The groupoids `RV[k]` and `VF[k]` -/

section Plain

variable {L : Language} {E : Type*} (M : SortedStructure L E (CanonicalSort O))
  (S : SortedSubstructure M)

/-- **Definition 3.6**, as a category: an object `(U, f)` of `RV[k]`. The morphisms are the
definable bijections between the sets (`RVCat.Hom`). -/
structure RVCat (k : ℕ) where
  /-- The object of `RV[k]`. -/
  obj : RVObject M S k

/-- A morphism `(U, f) → (V, g)` of `RV[k]`: a definable bijection `U → V`, with no condition on
the labels. -/
@[ext]
structure RVCat.Hom {k : ℕ} (U V : RVObject M S k) where
  /-- The bijection. -/
  toEquiv : U.carrier ≃ V.carrier
  definable : SortedDefinableOver M S.carrier
    (rvGraph (X := CanonicalSort O) fun x => (toEquiv x).val)

/-- **`RV[k]` is a groupoid**, with the composites and inverses of the definable bijections. -/
instance RVCat.instGroupoid {k : ℕ} : Groupoid (RVCat M S k) where
  Hom U V := RVCat.Hom M S U.obj V.obj
  id U := ⟨Equiv.refl _, definable_identity_label M S U.obj.definable⟩
  comp F G := ⟨F.toEquiv.trans G.toEquiv,
    definable_rvGraph_comp F.toEquiv G.toEquiv F.definable G.definable⟩
  inv F := ⟨F.toEquiv.symm, definable_rvGraph_inverse F.toEquiv F.definable⟩
  id_comp F := RVCat.Hom.ext (Equiv.refl_trans F.toEquiv)
  comp_id F := RVCat.Hom.ext (Equiv.trans_refl F.toEquiv)
  assoc F G H := RVCat.Hom.ext (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := RVCat.Hom.ext (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := RVCat.Hom.ext (Equiv.self_trans_symm F.toEquiv)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- Two objects are isomorphic in the groupoid `RV[k]` exactly when they are isomorphic in the
sense of the first paper. -/
theorem RVCat.nonempty_iso_iff {k : ℕ} (U V : RVCat M S k) :
    Nonempty (U ≅ V) ↔ U.obj.Isomorphic M S V.obj := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.toEquiv, e.hom.definable⟩
  · rintro ⟨e, he⟩
    exact ⟨(Groupoid.isoEquivHom U V).symm ⟨e, he⟩⟩

/-- **Definition 3.3**, as a category: an object of `VF[k]`, the first paper's `FieldObject`. The
morphisms are the definable bijections between the sets (`VFCat.Hom`). -/
structure VFCat (k : ℕ) where
  /-- The object of `VF[k]`. -/
  obj : FieldObject M S k

/-- A morphism `A → B` of `VF[k]`: a definable bijection between the sets. -/
@[ext]
structure VFCat.Hom {k : ℕ} (A B : FieldObject M S k) where
  /-- The bijection. -/
  toEquiv : A.carrier ≃ B.carrier
  definable : DefinableRelation M S.carrier
    (fun a b => ∃ h : a ∈ A.carrier, (toEquiv ⟨a, h⟩).val = b)

variable {M S}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem VFCat.definable_refl {V : TCsort → Type} [Finite (V .vf)] [Finite (V .rv)]
    {A : Set (SortedAssignment (CanonicalSort O) V)} (hA : SortedDefinableOver M S.carrier A) :
    DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ A, ((Equiv.refl A) ⟨a, h⟩).val = b) :=
  (DefinableRelation.diagonal.inter_left hA).congr fun _ _ =>
    ⟨fun ⟨h, ha⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨h, ha⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem VFCat.definable_trans {V W Y : TCsort → Type} [Finite (W .vf)] [Finite (W .rv)]
    {A : Set (SortedAssignment (CanonicalSort O) V)}
    {B : Set (SortedAssignment (CanonicalSort O) W)}
    {C : Set (SortedAssignment (CanonicalSort O) Y)} (e : A ≃ B) (f : B ≃ C)
    (he : DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ A, (e ⟨a, h⟩).val = b))
    (hf : DefinableRelation M S.carrier (fun b c => ∃ h : b ∈ B, (f ⟨b, h⟩).val = c)) :
    DefinableRelation M S.carrier (fun a c => ∃ h : a ∈ A, ((e.trans f) ⟨a, h⟩).val = c) := by
  refine (he.comp hf).congr fun a c => ?_
  constructor
  · rintro ⟨b, ⟨ha, eab⟩, hb, ebc⟩
    have eq : e ⟨a, ha⟩ = ⟨b, hb⟩ := Subtype.ext eab
    refine ⟨ha, ?_⟩
    change (f (e ⟨a, ha⟩)).val = c
    rw [eq]
    exact ebc
  · rintro ⟨ha, eq⟩
    exact ⟨(e ⟨a, ha⟩).val, ⟨ha, rfl⟩, (e ⟨a, ha⟩).property, eq⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem VFCat.definable_symm {V W : TCsort → Type}
    {A : Set (SortedAssignment (CanonicalSort O) V)}
    {B : Set (SortedAssignment (CanonicalSort O) W)}
    (e : A ≃ B) (he : DefinableRelation M S.carrier (fun a b => ∃ h : a ∈ A, (e ⟨a, h⟩).val = b)) :
    DefinableRelation M S.carrier (fun b a => ∃ h : b ∈ B, (e.symm ⟨b, h⟩).val = a) := by
  refine he.transpose.congr fun b a => ?_
  constructor
  · rintro ⟨ha, eq⟩
    have hb : b ∈ B := eq ▸ (e ⟨a, ha⟩).property
    have hEq : e ⟨a, ha⟩ = ⟨b, hb⟩ := Subtype.ext eq
    exact ⟨hb, congrArg Subtype.val (e.symm_apply_eq.2 hEq.symm)⟩
  · rintro ⟨hb, eq⟩
    have ha : a ∈ A := eq ▸ (e.symm ⟨b, hb⟩).property
    have hEq : e.symm ⟨b, hb⟩ = ⟨a, ha⟩ := Subtype.ext eq
    exact ⟨ha, congrArg Subtype.val (e.symm_apply_eq.1 hEq).symm⟩

variable (M S) in
/-- **`VF[k]` is a groupoid**, with the composites and inverses of the definable bijections. -/
instance VFCat.instGroupoid {k : ℕ} : Groupoid (VFCat M S k) where
  Hom A B := VFCat.Hom M S A.obj B.obj
  id A := ⟨Equiv.refl _, VFCat.definable_refl A.obj.definable⟩
  comp F G := ⟨F.toEquiv.trans G.toEquiv,
    VFCat.definable_trans F.toEquiv G.toEquiv F.definable G.definable⟩
  inv F := ⟨F.toEquiv.symm, VFCat.definable_symm F.toEquiv F.definable⟩
  id_comp F := VFCat.Hom.ext (Equiv.refl_trans F.toEquiv)
  comp_id F := VFCat.Hom.ext (Equiv.trans_refl F.toEquiv)
  assoc F G H := VFCat.Hom.ext (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := VFCat.Hom.ext (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := VFCat.Hom.ext (Equiv.self_trans_symm F.toEquiv)

omit [IsStrictOrderedRing K] hO in
/-- Two objects are isomorphic in the groupoid `VF[k]` exactly when their sets are definably
equivalent. -/
theorem VFCat.nonempty_iso_iff {k : ℕ} (A B : VFCat M S k) :
    Nonempty (A ≅ B) ↔ MixedDefinablyEquivalent M S A.obj.carrier B.obj.carrier := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.toEquiv, e.hom.definable⟩
  · rintro ⟨e, he⟩
    exact ⟨(Groupoid.isoEquivHom A B).symm ⟨e, he⟩⟩

end Plain

/-! ### Dimension and Jacobians in degree `0` -/

namespace DegreeZero

theorem rvDimLT_iff {n : ℕ} {B : Set (Fin n → RV0 O)} : RVDimLT O B 0 ↔ B = ∅ := by
  unfold RVDimLT
  rcases B.eq_empty_or_nonempty with rfl | h
  · simp [projectionDimensionWithBot]
  · rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty h]
    simp [h.ne_empty]

omit [IsStrictOrderedRing K] hO in
theorem vfDimLT_iff {n r : ℕ}
    {D : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin r)))} :
    VFDimLT D 0 ↔ D = ∅ := by
  unfold VFDimLT
  rcases D.eq_empty_or_nonempty with rfl | h
  · simp [vfDimensionWithBot]
  · rw [vfDimensionWithBot, dimensionWithBot_of_nonempty (h.image _)]
    simp [h.ne_empty]

theorem hasNormalizedJacobian_iff {C : Set ((Fin 0 → RV0 O) × (Fin 0 → RV0 O))}
    {u v : Fin 0 → RV0 O} {J : Residue O} :
    HasNormalizedJacobian O C u v J ↔ (u, v) ∈ C ∧ J = 1 := by
  constructor
  · rintro ⟨φ, D, ⟨U, V, -, -, hu, hv, -, hC⟩, -, hD⟩
    refine ⟨(hC u hu v hv).mpr (Subsingleton.elim _ _), ?_⟩
    rw [← hD, Matrix.det_isEmpty]
  · rintro ⟨huv, rfl⟩
    refine ⟨fun _ => v, 1, ⟨univ, univ, isOpen_univ, isOpen_univ, trivial, trivial,
      fun _ _ => trivial, fun x _ y _ => ?_⟩, fun i => i.elim0, Matrix.det_isEmpty⟩
    rw [Subsingleton.elim x u, Subsingleton.elim y v]
    simpa using huv

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvJacobian_eq_one (u v : Fin 0 → RV0 O) : rvJacobian O u v 1 = 1 := by
  rw [rvJacobian, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty, residueRV_one]
  rw [inv_one (G := RV0 O), mul_one (1 : RV0 O), mul_one (1 : RV0 O)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem absGammaJacobian_eq_one (u v : Fin 0 → RV0 O) : absGammaJacobian O u v = 1 := by
  rw [absGammaJacobian, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty]
  exact (mul_one _).trans inv_one

omit [IsStrictOrderedRing K] hO in
theorem hasVFJacobianAt_iff (g : (Fin 0 → K) → Fin 0 → K) (a : Fin 0 → K) (J : K) :
    HasVFJacobianAt g a J ↔ J = 1 := by
  constructor
  · rintro ⟨D, -, hD⟩
    rw [← hD, Matrix.det_isEmpty]
  · rintro rfl
    exact ⟨1, fun i => i.elim0, Matrix.det_isEmpty⟩

/-- The point of `VF^0 × RV₀^r` with `RV`-part `t`. -/
abbrev rvPoint {r : ℕ} (t : Fin r → RV0 O) :
    SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)) :=
  mixedPoint Fin.elim0 t

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvPoint_rv {r : ℕ} (a : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r))) :
    rvPoint (a .rv) = a := by
  funext s i
  cases s
  · exact i.elim0
  · rfl

end DegreeZero

/-! ### Sets without `VF`-coordinates -/

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

namespace DegreeZero

theorem isRVSet_empty {I : Type} : isRVSet M₀ S (∅ : Set (I → RV0 O)) := by
  simpa using isRVSet_iUnion (M := M₀) (S := S) (D := fun i : Fin 0 => i.elim0)

/-- A relation between tuples without `VF`-coordinates is definable exactly when the set of the
pairs of their `RV`-parts is. -/
theorem definableRelation_rv_iff {V W : TCsort → Type} [IsEmpty (V .vf)] [IsEmpty (W .vf)]
    (R : (V .rv → RV0 O) → (W .rv → RV0 O) → Prop) :
    DefinableRelation M₀ S.carrier
        (fun (a : SortedAssignment (CanonicalSort O) V)
          (b : SortedAssignment (CanonicalSort O) W) => R (a .rv) (b .rv)) ↔
      isRVSet M₀ S {w : V .rv ⊕ W .rv → RV0 O | R (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
  let f : ∀ s, SumVariables V W s → RVVariables (V .rv ⊕ W .rv) s
    | .vf => fun x => isEmptyElim x
    | .rv => id
  let g : ∀ s, RVVariables (V .rv ⊕ W .rv) s → SumVariables V W s
    | .vf => PEmpty.elim
    | .rv => id
  constructor
  · intro h
    have := h.pullback_relabel f
    unfold isRVSet
    convert this using 1
    ext a
    exact Iff.rfl
  · intro h
    have := h.pullback_relabel g
    unfold DefinableRelation
    convert this using 1
    ext a
    exact Iff.rfl

/-- A set in `RV₀^r` is definable exactly when it is as a set without `VF`-coordinates. -/
theorem isRVSet_iff {r : ℕ} (D : Set (Fin r → RV0 O)) :
    isRVSet M₀ S D ↔ SortedDefinableOver M₀ S.carrier
      {a : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)) | a .rv ∈ D} := by
  let f : ∀ s, MixedVariables 0 (Fin r) s → RVVariables (Fin r) s
    | .vf => Fin.elim0
    | .rv => id
  let g : ∀ s, RVVariables (Fin r) s → MixedVariables 0 (Fin r) s
    | .vf => PEmpty.elim
    | .rv => id
  constructor
  · intro h
    have := h.pullback_relabel g
    convert this using 1
    ext a
    exact Iff.rfl
  · intro h
    have := h.pullback_relabel f
    unfold isRVSet
    convert this using 1
    ext a
    exact Iff.rfl

/-- The `RV`-parts of a set in `VF^0 × RV₀^r`. -/
@[expose]
def rvPart {r : ℕ} (A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))) :
    Set (Fin r → RV0 O) :=
  {t | rvPoint t ∈ A}

/-- A set in `RV₀^r` seen as a set in `VF^0 × RV₀^r`. -/
@[expose]
def rvSet {r : ℕ} (D : Set (Fin r → RV0 O)) :
    Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r))) :=
  {a | a .rv ∈ D}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvPoint_mem_rvSet {r : ℕ} (D : Set (Fin r → RV0 O)) (t : Fin r → RV0 O) :
    rvPoint t ∈ rvSet D ↔ t ∈ D :=
  Iff.rfl

theorem isRVSet_rvPart {r : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    (hA : SortedDefinableOver M₀ S.carrier A) : isRVSet M₀ S (rvPart A) := by
  rw [isRVSet_iff]
  convert hA using 1
  ext a
  change rvPoint (a .rv) ∈ A ↔ a ∈ A
  rw [rvPoint_rv]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The set of `RV`-parts of a set in `VF^0 × RV₀^r` with finite `RV`-fibers is finite. -/
theorem rvPart_finite {r : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    (h : ∀ b : Fin 0 → K, {t : Fin r → RV0 O | (b, t) ∈ mixedTuple '' A}.Finite) :
    (rvPart A).Finite :=
  (h Fin.elim0).subset fun t ht => ⟨rvPoint t, ht, rfl⟩

/-- The set of an object of `RV[0]` is finite. -/
theorem finite_carrier (U : RVObject M₀ S 0) : U.carrier.Finite := by
  have h : U.label ⁻¹' {fun j => j.elim0} = univ :=
    eq_univ_of_forall fun _ => Subsingleton.elim _ _
  have := U.finiteFibers (fun j => j.elim0)
  rw [h] at this
  exact finite_coe_iff.mp (finite_univ_iff.mp this)

/-- The object of `RV[0]` with a finite definable set `D`. -/
@[expose]
def rvObject {r : ℕ} (D : Set (Fin r → RV0 O)) (hD : isRVSet M₀ S D) (hfin : D.Finite) :
    RVObject M₀ S 0 where
  arity := r
  carrier := D
  definable := hD
  label _ j := j.elim0
  graph := by
    have : rvGraph (X := CanonicalSort O) (fun (_ : D) (j : Fin 0) => (j.elim0 : RV0 O)) =
        {a | a .rv ∈ {w : Fin r ⊕ Fin 0 → RV0 O | w ∘ Sum.inl ∈ D}} := by
      ext a
      constructor
      · rintro ⟨x, hx, -⟩
        show a .rv ∘ Sum.inl ∈ D
        exact hx ▸ x.property
      · intro h
        exact ⟨⟨_, h⟩, rfl, funext fun j => j.elim0⟩
    rw [this]
    exact isRVSet_precomp Sum.inl hD
  nonzero _ j := j.elim0
  finiteFibers _ := by
    have := hfin.to_subtype
    exact toFinite _

section Transfer

variable {r r' r'' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}
  {C : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r'')))}
  {D : Set (Fin r → RV0 O)} {D' : Set (Fin r' → RV0 O)} {D'' : Set (Fin r'' → RV0 O)}

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem mem_iff_rv (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D)
    (a : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r))) : a ∈ A ↔ a .rv ∈ D := by
  rw [← hA, rvPoint_rv]

/-- For a set `A ⊆ VF^0 × RV₀^r` whose points are those of `D ⊆ RV₀^r`, the bijection `A ≃ D`
that forgets the empty `VF`-part. -/
@[expose]
def rvEquiv (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D) : A ≃ D where
  toFun a := ⟨a.val .rv, (mem_iff_rv hA a.val).mp a.property⟩
  invFun t := ⟨rvPoint t.val, (hA _).mpr t.property⟩
  left_inv a := Subtype.ext (rvPoint_rv a.val)
  right_inv _ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvEquiv_symm_mk (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D)
    (a : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r))) (h : a ∈ A)
    (h' : a .rv ∈ D) : (rvEquiv hA).symm ⟨a .rv, h'⟩ = ⟨a, h⟩ :=
  (rvEquiv hA).symm_apply_apply ⟨a, h⟩

/-- The bijection `A ≃ B` given by a bijection `D ≃ D'` of the `RV`-parts. -/
@[expose]
def transferEquiv (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D) (hB : ∀ t, rvPoint t ∈ B ↔ t ∈ D')
    (e : D ≃ D') : A ≃ B :=
  (rvEquiv hA).trans (e.trans (rvEquiv hB).symm)

/-- The bijection `D ≃ D'` of the `RV`-parts given by a bijection `A ≃ B`. -/
@[expose]
def untransferEquiv (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D) (hB : ∀ t, rvPoint t ∈ B ↔ t ∈ D')
    (F : A ≃ B) : D ≃ D' :=
  (rvEquiv hA).symm.trans (F.trans (rvEquiv hB))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem transferEquiv_refl (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D) :
    transferEquiv hA hA (Equiv.refl D) = Equiv.refl A :=
  Equiv.ext fun a => Subtype.ext (rvPoint_rv a.val)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem transferEquiv_trans (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D)
    (hB : ∀ t, rvPoint t ∈ B ↔ t ∈ D') (hC : ∀ t, rvPoint t ∈ C ↔ t ∈ D'') (e : D ≃ D')
    (f : D' ≃ D'') :
    transferEquiv hA hC (e.trans f) = (transferEquiv hA hB e).trans (transferEquiv hB hC f) :=
  Equiv.ext fun _ => rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem transferEquiv_untransferEquiv (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D)
    (hB : ∀ t, rvPoint t ∈ B ↔ t ∈ D') (F : A ≃ B) :
    transferEquiv hA hB (untransferEquiv hA hB F) = F :=
  Equiv.ext fun a => by simp [transferEquiv, untransferEquiv]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem untransferEquiv_transferEquiv (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D)
    (hB : ∀ t, rvPoint t ∈ B ↔ t ∈ D') (e : D ≃ D') :
    untransferEquiv hA hB (transferEquiv hA hB e) = e :=
  Equiv.ext fun t => by simp [transferEquiv, untransferEquiv]

/-- **The bridge between `VF^0 × RV₀` and `RV₀`**: a bijection `D ≃ D'` of `RV`-sets has a
definable graph exactly when the corresponding bijection `A ≃ B` of sets without
`VF`-coordinates does. -/
theorem definableRelation_transferEquiv_iff (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D)
    (hB : ∀ t, rvPoint t ∈ B ↔ t ∈ D') (e : D ≃ D') :
    DefinableRelation M₀ S.carrier
        (fun a b => ∃ h : a ∈ A, (transferEquiv hA hB e ⟨a, h⟩).val = b) ↔
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) := by
  have key : ∀ a b, (∃ h : a ∈ A, (transferEquiv hA hB e ⟨a, h⟩).val = b) ↔
      (∃ h : a .rv ∈ D, (e ⟨a .rv, h⟩).val = b .rv) := by
    intro a b
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨(mem_iff_rv hA a).mp h, rfl⟩
    · rintro ⟨h, hb⟩
      refine ⟨(mem_iff_rv hA a).mpr h, ?_⟩
      rw [← rvPoint_rv b, ← hb]
      rfl
  have hgraph : rvGraph (X := CanonicalSort O) (fun x => (e x).val) =
      {a | a .rv ∈ {w : Fin r ⊕ Fin r' → RV0 O |
        ∃ h : w ∘ Sum.inl ∈ D, (e ⟨w ∘ Sum.inl, h⟩).val = w ∘ Sum.inr}} := by
    ext a
    constructor
    · rintro ⟨x, hx, he⟩
      have h : a .rv ∘ Sum.inl ∈ D := hx ▸ x.property
      have hx' : (⟨a .rv ∘ Sum.inl, h⟩ : D) = x := Subtype.ext hx.symm
      show ∃ h : a .rv ∘ Sum.inl ∈ D, (e ⟨_, h⟩).val = a .rv ∘ Sum.inr
      exact ⟨h, by rw [hx']; exact he⟩
    · rintro ⟨h, he⟩
      exact ⟨⟨_, h⟩, rfl, he⟩
  rw [hgraph]
  constructor
  · intro h
    exact (definableRelation_rv_iff (V := MixedVariables 0 (Fin r))
      (W := MixedVariables 0 (Fin r'))
      (fun t s => ∃ h : t ∈ D, (e ⟨t, h⟩).val = s)).mp (h.congr key)
  · intro h
    exact ((definableRelation_rv_iff (V := MixedVariables 0 (Fin r))
      (W := MixedVariables 0 (Fin r'))
      (fun t s => ∃ h : t ∈ D, (e ⟨t, h⟩).val = s)).mpr h).congr fun a b => (key a b).symm

/-- A volume form on a set without `VF`-coordinates has a definable graph exactly when it has as
a function on the `RV`-parts. -/
theorem definableRelation_form_iff {W : Type*} (hA : ∀ t, rvPoint t ∈ A ↔ t ∈ D) (ω : A → W)
    (Q : RV0 O → W → Prop) :
    DefinableRelation M₀ S.carrier
        (fun (a : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))
          (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))) =>
            ∃ h : a ∈ A, Q (b .rv 0) (ω ⟨a, h⟩)) ↔
      isRVSet M₀ S {w : Fin r ⊕ Fin 1 → RV0 O |
        ∃ h : w ∘ Sum.inl ∈ D, Q (w (Sum.inr 0)) (ω ((rvEquiv hA).symm ⟨_, h⟩))} := by
  have key : ∀ (a : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))
      (b : SortedAssignment (CanonicalSort O) (RVVariables (Fin 1))),
      (∃ h : a ∈ A, Q (b .rv 0) (ω ⟨a, h⟩)) ↔
        ∃ h : a .rv ∈ D, Q (b .rv 0) (ω ((rvEquiv hA).symm ⟨a .rv, h⟩)) := by
    intro a b
    constructor
    · rintro ⟨h, hq⟩
      exact ⟨(mem_iff_rv hA a).mp h, by rwa [rvEquiv_symm_mk hA a h]⟩
    · rintro ⟨h, hq⟩
      exact ⟨(mem_iff_rv hA a).mpr h, by rwa [← rvEquiv_symm_mk hA a ((mem_iff_rv hA a).mpr h) h]⟩
  have h2 := definableRelation_rv_iff (S := S) (V := MixedVariables 0 (Fin r))
    (W := RVVariables (Fin 1)) (fun t s => ∃ h : t ∈ D, Q (s 0) (ω ((rvEquiv hA).symm ⟨t, h⟩)))
  exact ⟨fun h => h2.mp (h.congr key), fun h => (h2.mpr h).congr fun a b => (key a b).symm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The graph of an `RV`-volume form on a set in `RV₀`, as an `RV`-set. -/
theorem rvGraph_form_eq {n : ℕ} {U : Set (Fin n → RV0 O)} (ω : U → RV0 O) :
    rvGraph (X := CanonicalSort O) (fun x (_ : Fin 1) => (ω x : CanonicalSort O .rv)) =
      {a | a .rv ∈ {w : Fin n ⊕ Fin 1 → RV0 O |
        ∃ h : w ∘ Sum.inl ∈ U, w (Sum.inr 0) = ω ⟨_, h⟩}} := by
  ext a
  constructor
  · rintro ⟨x, hx, hω⟩
    have h : a .rv ∘ Sum.inl ∈ U := hx ▸ x.property
    have hx' : (⟨a .rv ∘ Sum.inl, h⟩ : U) = x := Subtype.ext hx.symm
    show ∃ h : a .rv ∘ Sum.inl ∈ U, a .rv (Sum.inr 0) = ω ⟨_, h⟩
    exact ⟨h, by rw [hx']; exact (congrFun hω 0).symm⟩
  · rintro ⟨h, hω⟩
    exact ⟨⟨_, h⟩, rfl, funext fun i => by rw [Subsingleton.elim i 0]; exact hω.symm⟩

/-- The graph of a `Γ`-volume form on a set in `RV₀`, as an `RV`-set. -/
theorem gammaGraph_eq {n : ℕ} {U : Set (Fin n → RV0 O)} (ω : U → SignedValueGroup O) :
    gammaGraph ω = {a | a .rv ∈ {w : Fin n ⊕ Fin 1 → RV0 O |
        ∃ h : w ∘ Sum.inl ∈ U,
          signedValue O hO.out (w (Sum.inr 0)) = (ω ⟨_, h⟩ : WithZero (SignedValueGroup O))}} := by
  ext a
  constructor
  · rintro ⟨x, hx, hω⟩
    have h : a .rv ∘ Sum.inl ∈ U := hx ▸ x.property
    have hx' : (⟨a .rv ∘ Sum.inl, h⟩ : U) = x := Subtype.ext hx.symm
    show ∃ h : a .rv ∘ Sum.inl ∈ U, signedValue O hO.out (a .rv (Sum.inr 0)) =
      (ω ⟨_, h⟩ : WithZero (SignedValueGroup O))
    exact ⟨h, by rw [hx']; exact hω⟩
  · rintro ⟨h, hω⟩
    exact ⟨⟨_, h⟩, rfl, hω⟩

end Transfer

end DegreeZero

/-! ### Isomorphisms in degree `0` -/

open DegreeZero

/-- **In degree `0` an isomorphism of `μRV` is a definable bijection preserving the volume
forms.** -/
theorem MuRVObject.isomorphic_zero_iff
    {U V : MuRVObject (canonicalStructure (L := L) O hO.out P) S 0} :
    U.Isomorphic V ↔ ∃ F : U.carrier ≃ V.carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (F x).val) ∧
        ∀ x, U.form x = V.form (F x) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.toEquiv, F.definable, fun x => ?_⟩
    obtain ⟨B, -, hB, hx⟩ := F.generic
    rw [rvDimLT_iff] at hB
    obtain ⟨J, hJ, h⟩ := hx x (by simp [hB])
    rw [(hasNormalizedJacobian_iff.mp hJ).2, rvJacobian_eq_one] at h
    exact h.trans (mul_one (V.form (F.toEquiv x)))
  · rintro ⟨F, hF, hω⟩
    refine ⟨⟨F, hF, ⟨∅, isRVSet_empty, rvDimLT_empty O 0, fun x _ => ⟨1,
      hasNormalizedJacobian_iff.mpr ⟨⟨x, rfl⟩, rfl⟩, ?_⟩⟩, fun x => ?_⟩⟩
    · change U.form x = V.form (F x) * rvJacobian O _ _ 1
      rw [rvJacobian_eq_one, hω x]
      exact (mul_one (V.form (F x))).symm
    · change unsignedValue O (U.form x) = unsignedValue O (V.form (F x)) * absGammaJacobian O _ _
      rw [absGammaJacobian_eq_one, hω x]
      exact (mul_one (unsignedValue O (V.form (F x)))).symm

/-- **In degree `0` an isomorphism of `μΓRV` is a definable bijection preserving the volume
forms.** -/
theorem MuGammaRVObject.isomorphic_zero_iff
    {U V : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S 0} :
    U.Isomorphic V ↔ ∃ F : U.carrier ≃ V.carrier,
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (F x).val) ∧
        ∀ x, U.form x = V.form (F x) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.toEquiv, F.definable, fun x => ?_⟩
    obtain ⟨B, -, hB, hx⟩ := F.generic
    rw [rvDimLT_iff] at hB
    obtain ⟨J, hJ, h⟩ := hx x (by simp [hB])
    rw [(hasNormalizedJacobian_iff.mp hJ).2, rvJacobian_eq_one, map_one] at h
    exact WithZero.coe_injective (h.trans (mul_one _))
  · rintro ⟨F, hF, hω⟩
    refine ⟨⟨F, hF, ⟨∅, isRVSet_empty, rvDimLT_empty O 0, fun x _ => ⟨1,
      hasNormalizedJacobian_iff.mpr ⟨⟨x, rfl⟩, rfl⟩, ?_⟩⟩, fun x => ?_⟩⟩
    · change (U.form x : WithZero (SignedValueGroup O)) =
        V.form (F x) * signedValue O hO.out (rvJacobian O _ _ 1)
      rw [rvJacobian_eq_one, map_one, hω x]
      exact (mul_one _).symm
    · change (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
        ((V.form (F x)).2 : O.ValueGroupˣ) * absGammaJacobian O _ _
      rw [absGammaJacobian_eq_one, hω x]
      exact (mul_one _).symm

theorem EssentialBijection.domain_eq_of_zero {r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}
    (F : EssentialBijection (M := M₀) (S := S) 0 A B) : F.domain = A :=
  Subset.antisymm F.domain_subset (sdiff_eq_empty.mp (vfDimLT_iff.mp F.domain_small))

theorem EssentialBijection.range_eq_of_zero {r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}
    (F : EssentialBijection (M := M₀) (S := S) 0 A B) : F.range = B :=
  Subset.antisymm F.range_subset (sdiff_eq_empty.mp (vfDimLT_iff.mp F.range_small))

/-- In degree `0` an essential bijection has Jacobian `1` at every point of its domain. -/
theorem EssentialBijection.hasVFJacobian_of_zero {r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}
    (F : EssentialBijection (M := M₀) (S := S) 0 A B) (x : F.domain) :
    F.HasVFJacobian x 1 := by
  refine ⟨univ, fun _ => Fin.elim0, isOpen_univ, trivial, fun a _ => ?_,
    (hasVFJacobianAt_iff _ _ _).mpr rfl⟩
  have ha : mixedPoint (O := O) a (x.val .rv) = x.val := by
    rw [Subsingleton.elim (a : Fin 0 → K) Fin.elim0]
    exact rvPoint_rv x.val
  have hm : mixedPoint (O := O) a (x.val .rv) ∈ F.domain := by rw [ha]; exact x.property
  have hx : (⟨_, hm⟩ : F.domain) = x := Subtype.ext ha
  exact ⟨hm, by rw [hx], Subsingleton.elim _ _⟩

/-- The essential bijection of degree `0` given by a definable bijection. -/
@[expose]
def EssentialBijection.ofEquivZero {r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (F : A ≃ B)
    (hF : DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A, (F ⟨a, h⟩).val = b)) :
    EssentialBijection (M := M₀) (S := S) 0 A B where
  domain := A
  range := B
  domain_subset := subset_rfl
  range_subset := subset_rfl
  domain_definable := hA
  range_definable := hB
  domain_small := vfDimLT_iff.mpr Set.sdiff_self
  range_small := vfDimLT_iff.mpr Set.sdiff_self
  equiv := F
  definable := hF

/-- The bijection `A ≃ B` underlying an essential bijection of degree `0`. -/
@[expose]
def EssentialBijection.toEquivZero {r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}
    (F : EssentialBijection (M := M₀) (S := S) 0 A B) : A ≃ B :=
  (Equiv.subtypeEquivProp (p := (· ∈ A)) (q := (· ∈ F.domain))
    (by rw [F.domain_eq_of_zero])).trans
    (F.equiv.trans (Equiv.subtypeEquivProp (p := (· ∈ F.range)) (q := (· ∈ B))
      (by rw [F.range_eq_of_zero])))

theorem EssentialBijection.definable_toEquivZero {r r' : ℕ}
    {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r)))}
    {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r')))}
    (F : EssentialBijection (M := M₀) (S := S) 0 A B) :
    DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A, (F.toEquivZero ⟨a, h⟩).val = b) :=
  F.definable.congr fun a b => by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨F.domain_eq_of_zero ▸ h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨F.domain_eq_of_zero.symm ▸ h, rfl⟩

/-- **In degree `0` an isomorphism of `μVF` is a definable bijection preserving the volume
forms.** -/
theorem MuVFObject.isomorphic_zero_iff
    {A B : MuVFObject (canonicalStructure (L := L) O hO.out P) S 0} :
    A.Isomorphic B ↔ ∃ F : A.carrier ≃ B.carrier,
      DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A.carrier, (F ⟨a, h⟩).val = b) ∧
        ∀ x, A.form x = B.form (F x) := by
  constructor
  · rintro ⟨G⟩
    refine ⟨G.toEssential.toEquivZero, G.toEssential.definable_toEquivZero, fun x => ?_⟩
    obtain ⟨N, -, hN, hx⟩ := G.generic
    rw [vfDimLT_iff] at hN
    obtain ⟨J, ⟨U, g, -, -, -, hJ⟩, h⟩ :=
      hx ⟨x.val, G.toEssential.domain_eq_of_zero.symm ▸ x.property⟩ (by simp [hN])
    rw [(hasVFJacobianAt_iff _ _ _).mp hJ, map_one] at h
    rw [h, mul_one (B.form _)]
    rfl
  · rintro ⟨F, hF, hω⟩
    let G := EssentialBijection.ofEquivZero A.definable B.definable F hF
    refine ⟨⟨G, ∅, ?_, vfDimLT_iff.mpr rfl, fun x _ => ⟨1, G.hasVFJacobian_of_zero x, ?_⟩⟩⟩
    · simpa using SortedDefinableOver.iUnion (M := M₀) (A := S.carrier)
        (B := fun i : Fin 0 => (i.elim0 : Set (SortedAssignment (CanonicalSort O)
          (MixedVariables 0 (Fin A.rvArity)))))
    · rw [map_one, mul_one (B.form _)]
      exact hω x

/-- **In degree `0` an isomorphism of `μΓVF` is a definable bijection preserving the volume
forms.** -/
theorem MuGammaVFObject.isomorphic_zero_iff
    {A B : MuGammaVFObject (canonicalStructure (L := L) O hO.out P) S 0} :
    A.Isomorphic B ↔ ∃ F : A.carrier ≃ B.carrier,
      DefinableRelation M₀ S.carrier (fun a b => ∃ h : a ∈ A.carrier, (F ⟨a, h⟩).val = b) ∧
        ∀ x, A.form x = B.form (F x) := by
  constructor
  · rintro ⟨G⟩
    refine ⟨G.toEssential.toEquivZero, G.toEssential.definable_toEquivZero, fun x => ?_⟩
    obtain ⟨N, -, hN, hx⟩ := G.generic
    rw [vfDimLT_iff] at hN
    obtain ⟨J, ⟨U, g, -, -, -, hJ⟩, h⟩ :=
      hx ⟨x.val, G.toEssential.domain_eq_of_zero.symm ▸ x.property⟩ (by simp [hN])
    rw [(hasVFJacobianAt_iff _ _ _).mp hJ, map_one] at h
    exact WithZero.coe_injective (h.trans (mul_one _))
  · rintro ⟨F, hF, hω⟩
    let G := EssentialBijection.ofEquivZero A.definable B.definable F hF
    refine ⟨⟨G, ∅, ?_, vfDimLT_iff.mpr rfl, fun x _ => ⟨1, G.hasVFJacobian_of_zero x, ?_⟩⟩⟩
    · simpa using SortedDefinableOver.iUnion (M := M₀) (A := S.carrier)
        (B := fun i : Fin 0 => (i.elim0 : Set (SortedAssignment (CanonicalSort O)
          (MixedVariables 0 (Fin A.rvArity)))))
    · rw [map_one]
      exact (congrArg (fun c : SignedValueGroup O => (c : WithZero (SignedValueGroup O)))
        (hω x)).trans (mul_one _).symm

/-- An isomorphism of `μVF[0]` in terms of the `RV`-parts of the sets. -/
theorem MuVFObject.isomorphic_zero_iff_rv
    {A B : MuVFObject (canonicalStructure (L := L) O hO.out P) S 0}
    {D : Set (Fin A.rvArity → RV0 O)} {D' : Set (Fin B.rvArity → RV0 O)}
    (hA : ∀ t, rvPoint t ∈ A.carrier ↔ t ∈ D) (hB : ∀ t, rvPoint t ∈ B.carrier ↔ t ∈ D') :
    A.Isomorphic B ↔ ∃ e : D ≃ D',
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
        ∀ x, A.form ((rvEquiv hA).symm x) = B.form ((rvEquiv hB).symm (e x)) := by
  rw [isomorphic_zero_iff]
  constructor
  · rintro ⟨F, hF, hω⟩
    refine ⟨untransferEquiv hA hB F, (definableRelation_transferEquiv_iff hA hB _).mp ?_,
      fun x => ?_⟩
    · rwa [transferEquiv_untransferEquiv]
    · rw [hω]
      simp [untransferEquiv]
  · rintro ⟨e, he, hω⟩
    refine ⟨transferEquiv hA hB e, (definableRelation_transferEquiv_iff hA hB e).mpr he,
      fun a => ?_⟩
    have := hω (rvEquiv hA a)
    rwa [Equiv.symm_apply_apply] at this

/-- An isomorphism of `μΓVF[0]` in terms of the `RV`-parts of the sets. -/
theorem MuGammaVFObject.isomorphic_zero_iff_rv
    {A B : MuGammaVFObject (canonicalStructure (L := L) O hO.out P) S 0}
    {D : Set (Fin A.rvArity → RV0 O)} {D' : Set (Fin B.rvArity → RV0 O)}
    (hA : ∀ t, rvPoint t ∈ A.carrier ↔ t ∈ D) (hB : ∀ t, rvPoint t ∈ B.carrier ↔ t ∈ D') :
    A.Isomorphic B ↔ ∃ e : D ≃ D',
      SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) fun x => (e x).val) ∧
        ∀ x, A.form ((rvEquiv hA).symm x) = B.form ((rvEquiv hB).symm (e x)) := by
  rw [isomorphic_zero_iff]
  constructor
  · rintro ⟨F, hF, hω⟩
    refine ⟨untransferEquiv hA hB F, (definableRelation_transferEquiv_iff hA hB _).mp ?_,
      fun x => ?_⟩
    · rwa [transferEquiv_untransferEquiv]
    · rw [hω]
      simp [untransferEquiv]
  · rintro ⟨e, he, hω⟩
    refine ⟨transferEquiv hA hB e, (definableRelation_transferEquiv_iff hA hB e).mpr he,
      fun a => ?_⟩
    have := hω (rvEquiv hA a)
    rwa [Equiv.symm_apply_apply] at this

/-! ### `μVF[0]` and `μRV[0]` -/

/-- **The objects of `μVF[0]` are finite definable sets in `RV₀` with a volume form**: the object
of `μRV[0]` with the set of `RV`-parts of `A` and the same volume form. -/
@[expose]
def MuVFObject.toRV0 (A : MuVFObject (canonicalStructure (L := L) O hO.out P) S 0) :
    MuRVObject M₀ S 0 where
  toRVObject := rvObject (rvPart A.carrier) (isRVSet_rvPart A.definable)
    (rvPart_finite A.finiteFibers)
  form x := A.form ((rvEquiv (D := rvPart A.carrier) fun _ => Iff.rfl).symm x)
  form_ne_zero _ := A.form_ne_zero _
  form_graph := by
    rw [rvGraph_form_eq]
    exact (definableRelation_form_iff (D := rvPart A.carrier) (fun _ => Iff.rfl) A.form
      (· = ·)).mp A.form_graph

/-- The object of `μVF[0]` with the set `U` seen without `VF`-coordinates. -/
@[expose]
def MuRVObject.toVF0 (U : MuRVObject (canonicalStructure (L := L) O hO.out P) S 0) :
    MuVFObject M₀ S 0 where
  rvArity := U.arity
  carrier := rvSet U.carrier
  definable := (isRVSet_iff _).mp U.definable
  dimension := ambient_vf_dimension_bound _
  finiteFibers _ := (finite_carrier U.toRVObject).subset fun r ⟨a, ha, he⟩ => by
    have : a .rv = r := congrArg Prod.snd he
    exact this ▸ ha
  form a := U.form (rvEquiv (rvPoint_mem_rvSet U.carrier) a)
  form_ne_zero _ := U.form_ne_zero _
  form_graph := by
    refine (definableRelation_form_iff (S := S) (rvPoint_mem_rvSet U.carrier)
      (fun a => U.form (rvEquiv (rvPoint_mem_rvSet U.carrier) a)) (· = ·)).mpr ?_
    have := U.form_graph
    rw [rvGraph_form_eq] at this
    exact this

/-- **`μVF[0] → μRV[0]` preserves and reflects isomorphisms.** -/
theorem MuVFObject.isomorphic_iff_toRV0
    {A B : MuVFObject (canonicalStructure (L := L) O hO.out P) S 0} :
    A.Isomorphic B ↔ A.toRV0.Isomorphic B.toRV0 := by
  rw [isomorphic_zero_iff_rv (D := rvPart A.carrier) (D' := rvPart B.carrier) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl), MuRVObject.isomorphic_zero_iff]
  rfl

/-- **`μRV[0] → μVF[0]` preserves and reflects isomorphisms.** -/
theorem MuRVObject.isomorphic_iff_toVF0
    {U V : MuRVObject (canonicalStructure (L := L) O hO.out P) S 0} :
    U.Isomorphic V ↔ U.toVF0.Isomorphic V.toVF0 := by
  rw [MuVFObject.isomorphic_zero_iff_rv (rvPoint_mem_rvSet U.carrier)
    (rvPoint_mem_rvSet V.carrier), isomorphic_zero_iff]
  rfl

/-- The round trip `μRV[0] → μVF[0] → μRV[0]` is the identity up to isomorphism. -/
theorem MuRVObject.toVF0_toRV0_isomorphic
    (U : MuRVObject (canonicalStructure (L := L) O hO.out P) S 0) :
    U.toVF0.toRV0.Isomorphic U :=
  isomorphic_zero_iff.mpr ⟨Equiv.refl _, definable_identity_label M₀ S U.definable, fun _ => rfl⟩

/-- The round trip `μVF[0] → μRV[0] → μVF[0]` is the identity up to isomorphism. -/
theorem MuVFObject.toRV0_toVF0_isomorphic
    (A : MuVFObject (canonicalStructure (L := L) O hO.out P) S 0) :
    A.toRV0.toVF0.Isomorphic A :=
  (isomorphic_zero_iff_rv (A := A.toRV0.toVF0) (B := A) (D := rvPart A.carrier)
    (D' := rvPart A.carrier) (fun _ => Iff.rfl) (fun _ => Iff.rfl)).mpr
    ⟨Equiv.refl _, definable_identity_label M₀ S (isRVSet_rvPart A.definable), fun _ => rfl⟩

variable (S) in
/-- **`μVF[0]` and `μRV[0]` have the same isomorphism classes**: the bijection induced by
`MuVFObject.toRV0`, with inverse induced by `MuRVObject.toVF0`. -/
@[expose]
def muVFZeroEquiv :
    Quot (MuVFObject.Isomorphic (M := canonicalStructure (L := L) O hO.out P) (S := S) (k := 0)) ≃
      Quot (MuRVObject.Isomorphic (M := canonicalStructure (L := L) O hO.out P) (S := S)
        (k := 0)) where
  toFun := Quot.map MuVFObject.toRV0 fun _ _ h => MuVFObject.isomorphic_iff_toRV0.mp h
  invFun := Quot.map MuRVObject.toVF0 fun _ _ h => MuRVObject.isomorphic_iff_toVF0.mp h
  left_inv := Quot.ind fun A => Quot.sound (MuVFObject.toRV0_toVF0_isomorphic A)
  right_inv := Quot.ind fun U => Quot.sound (MuRVObject.toVF0_toRV0_isomorphic U)

/-! ### `μΓVF[0]` and `μΓRV[0]` -/

/-- **The objects of `μΓVF[0]` are finite definable sets in `RV₀` with a `Γ`-volume form**: the
object of `μΓRV[0]` with the set of `RV`-parts of `A` and the same volume form. -/
@[expose]
def MuGammaVFObject.toRV0 (A : MuGammaVFObject (canonicalStructure (L := L) O hO.out P) S 0) :
    MuGammaRVObject M₀ S 0 where
  toRVObject := rvObject (rvPart A.carrier) (isRVSet_rvPart A.definable)
    (rvPart_finite A.finiteFibers)
  form x := A.form ((rvEquiv (D := rvPart A.carrier) fun _ => Iff.rfl).symm x)
  form_graph := by
    rw [gammaGraph_eq]
    exact (definableRelation_form_iff (D := rvPart A.carrier) (fun _ => Iff.rfl) A.form
      (fun s c => signedValue O hO.out s = (c : WithZero (SignedValueGroup O)))).mp A.form_graph

/-- The object of `μΓVF[0]` with the set `U` seen without `VF`-coordinates. -/
@[expose]
def MuGammaRVObject.toVF0 (U : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S 0) :
    MuGammaVFObject M₀ S 0 where
  rvArity := U.arity
  carrier := rvSet U.carrier
  definable := (isRVSet_iff _).mp U.definable
  dimension := ambient_vf_dimension_bound _
  finiteFibers _ := (finite_carrier U.toRVObject).subset fun r ⟨a, ha, he⟩ => by
    have : a .rv = r := congrArg Prod.snd he
    exact this ▸ ha
  form a := U.form (rvEquiv (rvPoint_mem_rvSet U.carrier) a)
  form_graph := by
    refine (definableRelation_form_iff (S := S) (rvPoint_mem_rvSet U.carrier)
      (fun a => U.form (rvEquiv (rvPoint_mem_rvSet U.carrier) a))
      (fun s c => signedValue O hO.out s = (c : WithZero (SignedValueGroup O)))).mpr ?_
    have := U.form_graph
    rw [gammaGraph_eq] at this
    exact this

/-- **`μΓVF[0] → μΓRV[0]` preserves and reflects isomorphisms.** -/
theorem MuGammaVFObject.isomorphic_iff_toRV0
    {A B : MuGammaVFObject (canonicalStructure (L := L) O hO.out P) S 0} :
    A.Isomorphic B ↔ A.toRV0.Isomorphic B.toRV0 := by
  rw [isomorphic_zero_iff_rv (D := rvPart A.carrier) (D' := rvPart B.carrier) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl), MuGammaRVObject.isomorphic_zero_iff]
  rfl

/-- **`μΓRV[0] → μΓVF[0]` preserves and reflects isomorphisms.** -/
theorem MuGammaRVObject.isomorphic_iff_toVF0
    {U V : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S 0} :
    U.Isomorphic V ↔ U.toVF0.Isomorphic V.toVF0 := by
  rw [MuGammaVFObject.isomorphic_zero_iff_rv (rvPoint_mem_rvSet U.carrier)
    (rvPoint_mem_rvSet V.carrier), isomorphic_zero_iff]
  rfl

/-- The round trip `μΓRV[0] → μΓVF[0] → μΓRV[0]` is the identity up to isomorphism. -/
theorem MuGammaRVObject.toVF0_toRV0_isomorphic
    (U : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S 0) :
    U.toVF0.toRV0.Isomorphic U :=
  isomorphic_zero_iff.mpr ⟨Equiv.refl _, definable_identity_label M₀ S U.definable, fun _ => rfl⟩

/-- The round trip `μΓVF[0] → μΓRV[0] → μΓVF[0]` is the identity up to isomorphism. -/
theorem MuGammaVFObject.toRV0_toVF0_isomorphic
    (A : MuGammaVFObject (canonicalStructure (L := L) O hO.out P) S 0) :
    A.toRV0.toVF0.Isomorphic A :=
  (isomorphic_zero_iff_rv (A := A.toRV0.toVF0) (B := A) (D := rvPart A.carrier)
    (D' := rvPart A.carrier) (fun _ => Iff.rfl) (fun _ => Iff.rfl)).mpr
    ⟨Equiv.refl _, definable_identity_label M₀ S (isRVSet_rvPart A.definable), fun _ => rfl⟩

variable (S) in
/-- **`μΓVF[0]` and `μΓRV[0]` have the same isomorphism classes**: the bijection induced by
`MuGammaVFObject.toRV0`, with inverse induced by `MuGammaRVObject.toVF0`. -/
@[expose]
def muGammaVFZeroEquiv :
    Quot (MuGammaVFObject.Isomorphic (M := canonicalStructure (L := L) O hO.out P) (S := S)
        (k := 0)) ≃
      Quot (MuGammaRVObject.Isomorphic (M := canonicalStructure (L := L) O hO.out P) (S := S)
        (k := 0)) where
  toFun := Quot.map MuGammaVFObject.toRV0 fun _ _ h => MuGammaVFObject.isomorphic_iff_toRV0.mp h
  invFun := Quot.map MuGammaRVObject.toVF0 fun _ _ h => MuGammaRVObject.isomorphic_iff_toVF0.mp h
  left_inv := Quot.ind fun A => Quot.sound (MuGammaVFObject.toRV0_toVF0_isomorphic A)
  right_inv := Quot.ind fun U => Quot.sound (MuGammaRVObject.toVF0_toRV0_isomorphic U)

/-! ### `VF[0]` and `RV[0]` -/

/-- The first paper's lift of an object of `RV[0]` is its set without `VF`-coordinates. -/
theorem DegreeZero.rvPoint_mem_lift_iff (U : RVObject (canonicalStructure (L := L) O hO.out P) S 0)
    (t : Fin U.arity → RV0 O) : rvPoint t ∈ ObjectLift.carrier U ↔ t ∈ U.carrier :=
  ⟨fun ⟨u, hu, _⟩ => by
    have : u.val = t := hu
    exact this ▸ u.property, fun h => ⟨⟨t, h⟩, rfl, funext fun j => j.elim0⟩⟩

variable (S) in
/-- **The inclusion `RV[0] → VF[0]`**: an `RV`-set seen as a set without `VF`-coordinates, which is
the first paper's lift `liftFieldObject` in degree `0`. -/
@[expose]
def rvToVFZero : RVCat M₀ S 0 ⥤ VFCat M₀ S 0 where
  obj U := ⟨liftFieldObject U.obj⟩
  map {U V} F := ⟨transferEquiv (rvPoint_mem_lift_iff U.obj) (rvPoint_mem_lift_iff V.obj) F.toEquiv,
    (definableRelation_transferEquiv_iff _ _ F.toEquiv).mpr F.definable⟩
  map_id U := VFCat.Hom.ext (transferEquiv_refl (rvPoint_mem_lift_iff U.obj))
  map_comp {U V W} F G := VFCat.Hom.ext (transferEquiv_trans (rvPoint_mem_lift_iff U.obj)
    (rvPoint_mem_lift_iff V.obj) (rvPoint_mem_lift_iff W.obj) F.toEquiv G.toEquiv)

variable (S) in
/-- **`RV[0] → VF[0]` is full and faithful**: the definable bijections between the lifts are the
lifts of the definable bijections between the `RV`-sets. -/
@[expose]
def rvToVFZeroFullyFaithful : (rvToVFZero S (L := L) (P := P)).FullyFaithful where
  preimage {U V} G := ⟨untransferEquiv (rvPoint_mem_lift_iff U.obj) (rvPoint_mem_lift_iff V.obj)
      G.toEquiv, (definableRelation_transferEquiv_iff (rvPoint_mem_lift_iff U.obj)
        (rvPoint_mem_lift_iff V.obj) _).mp (by
        rw [transferEquiv_untransferEquiv]
        exact G.definable)⟩
  map_preimage {U V} G := VFCat.Hom.ext (transferEquiv_untransferEquiv _ _ G.toEquiv)
  preimage_map {U V} F := RVCat.Hom.ext (untransferEquiv_transferEquiv _ _ F.toEquiv)

instance : (rvToVFZero S (L := L) (P := P)).Full := (rvToVFZeroFullyFaithful S).full

instance : (rvToVFZero S (L := L) (P := P)).Faithful := (rvToVFZeroFullyFaithful S).faithful

/-- **Every object of `VF[0]` without `VF`-coordinates is isomorphic to the lift of an object of
`RV[0]`.** -/
theorem rvToVFZero_essImage_of_vfArity_eq_zero {A : VFCat M₀ S 0} (h : A.obj.vfArity = 0) :
    (rvToVFZero S (L := L) (P := P)).essImage A := by
  obtain ⟨⟨n, m, C, hC, hdim, hfin⟩⟩ := A
  change n = 0 at h
  subst h
  let U : RVObject M₀ S 0 := rvObject (rvPart C) (isRVSet_rvPart hC) (rvPart_finite hfin)
  refine ⟨⟨U⟩, ⟨(Groupoid.isoEquivHom _ _).symm ⟨transferEquiv (rvPoint_mem_lift_iff U)
    (D' := rvPart C) (fun _ => Iff.rfl) (Equiv.refl _),
    (definableRelation_transferEquiv_iff _ _ _).mpr
      (definable_identity_label M₀ S (isRVSet_rvPart hC))⟩⟩⟩

variable (S) in
/-- The objects of `VF[0]` without `VF`-coordinates. -/
@[expose]
def VFCat.NoVFCoordinates : ObjectProperty (VFCat M₀ S 0) := fun A => A.obj.vfArity = 0

variable (S) in
/-- The inclusion `RV[0] → VF[0]`, with values in the objects without `VF`-coordinates. -/
abbrev rvToVFZeroNoVF :
    RVCat M₀ S 0 ⥤ (VFCat.NoVFCoordinates S (L := L) (P := P)).FullSubcategory :=
  ObjectProperty.lift _ (rvToVFZero S) fun _ => rfl

instance : (rvToVFZeroNoVF S (L := L) (P := P)).EssSurj where
  mem_essImage A := by
    obtain ⟨U, ⟨e⟩⟩ := rvToVFZero_essImage_of_vfArity_eq_zero A.property
    exact ⟨U, ⟨ObjectProperty.isoMk _ e⟩⟩

instance : (rvToVFZeroNoVF S (L := L) (P := P)).IsEquivalence where

variable (S) in
/-- **`RV[0]` is equivalent to `VF[0]` restricted to the objects without `VF`-coordinates**, by
the inclusion `rvToVFZero`. -/
@[expose]
def rvZeroEquivalence :
    RVCat M₀ S 0 ≌ (VFCat.NoVFCoordinates S (L := L) (P := P)).FullSubcategory :=
  (rvToVFZeroNoVF S).asEquivalence

end Canonical

end Main

/-! ### Objects of `VF[0]` with `VF`-coordinates -/

section LeastArity

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The order topology of `K` is the topology used for the dimensions here. -/
local instance degreeZeroOrderTopology : OrderTopology K := ⟨rfl⟩

open DegreeZero

/-- A set with a definable injection into a set without `VF`-coordinates is definably equivalent
to a definable set in `RV₀`. -/
theorem DegreeZero.exists_rvSet_equiv {n m : ℕ}
    {C : Set (SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))}
    (hC : SortedDefinableOver M₀ S.carrier C) {T : Type} [Finite T]
    (f : (mixedTuple '' C) ↪ MixedTuple (CanonicalSort O) 0 T)
    (hf : SortedDefinableOver M₀ S.carrier
      {a : ∀ s, (MixedVariables n (Fin m) s ⊕ MixedVariables 0 T s) → CanonicalSort O s |
        ∃ x : mixedTuple '' C, x.val = mixedTuple (fun s => a s ∘ Sum.inl) ∧
          f x = mixedTuple (fun s => a s ∘ Sum.inr)}) :
    ∃ (r : ℕ) (D : Set (Fin r → RV0 O)) (_ : isRVSet M₀ S D) (e : C ≃ D),
      DefinableRelation M₀ S.carrier
        (fun a (b : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin r))) =>
          ∃ h : a ∈ C, rvPoint (e ⟨a, h⟩).val = b) := by
  classical
  let eT : T ≃ Fin (Nat.card T) := Finite.equivFin T
  let g : ∀ s, MixedVariables 0 T s → MixedVariables 0 (Fin (Nat.card T)) s
    | .vf => id
    | .rv => eT
  let ren : ∀ s, SumVariables (MixedVariables n (Fin m)) (MixedVariables 0 T) s →
      SumVariables (MixedVariables n (Fin m)) (MixedVariables 0 (Fin (Nat.card T))) s :=
    fun s => Sum.map id (g s)
  let G : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)) →
      SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin (Nat.card T))) → Prop :=
    fun a b => ∃ x : mixedTuple '' C, x.val = mixedTuple a ∧ f x = mixedTuple (fun s => b s ∘ g s)
  have hG : DefinableRelation M₀ S.carrier G := hf.pullback_relabel ren
  let pt (c : C) : mixedTuple '' C := ⟨mixedTuple c.val, c.val, c.property, rfl⟩
  let φ : C → (Fin (Nat.card T) → RV0 O) := fun c => (f (pt c)).2 ∘ eT.symm
  have hφ : Function.Injective φ := by
    intro c c' h
    have h2 : (f (pt c)).2 = (f (pt c')).2 := funext fun t => by
      simpa [φ] using congrFun h (eT t)
    have hx := f.injective (Prod.ext (Subsingleton.elim _ _) h2)
    exact Subtype.ext (mixedTuple_injective (congrArg Subtype.val hx))
  let e : C ≃ Set.range φ := Equiv.ofInjective φ hφ
  have key : ∀ a b, (∃ h : a ∈ C, rvPoint (e ⟨a, h⟩).val = b) ↔ G a b := by
    intro a b
    constructor
    · rintro ⟨h, hb⟩
      refine ⟨pt ⟨a, h⟩, rfl, Prod.ext (Subsingleton.elim _ _) (funext fun t => ?_)⟩
      show (f (pt ⟨a, h⟩)).2 t = b .rv (eT t)
      have hb' : φ ⟨a, h⟩ = b .rv := congrArg (fun z => z .rv) hb
      have := congrFun hb' (eT t)
      simpa [φ] using this
    · rintro ⟨x, hx, hfx⟩
      obtain ⟨c, hc, hcx⟩ := x.property
      have hca : c = a := mixedTuple_injective (hcx.trans hx)
      subst hca
      refine ⟨hc, ?_⟩
      rw [← rvPoint_rv b]
      congr 1
      have hpt : pt ⟨c, hc⟩ = x := Subtype.ext hcx
      change (f (pt ⟨c, hc⟩)).2 ∘ eT.symm = b .rv
      rw [hpt, hfx]
      funext t
      simp [mixedTuple, g]
  have hD : isRVSet M₀ S (Set.range φ) := by
    rw [isRVSet_iff]
    convert hG.image hC using 1
    ext b
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c.val, c.property, (key _ _).mp ⟨c.property, ?_⟩⟩
      rw [← rvPoint_rv b, ← hc]
      rfl
    · rintro ⟨a, -, hab⟩
      obtain ⟨h, hb⟩ := (key a b).mpr hab
      exact ⟨⟨a, h⟩, (congrArg (fun z => z .rv) hb : _)⟩
  exact ⟨_, _, hD, e, hG.congr fun a b => (key a b).symm⟩

/-- **A finite object of `VF[0]` is isomorphic to the lift of an object of `RV[0]`**, over a base
of the first paper's main theorem: by Lemma 2.26 of the first paper
(`FixedBaseUnconditionalIntegration.leastFieldArity`), its set has a definable injection into a
set without `VF`-coordinates. -/
theorem rvToVFZero_essImage_of_finite {neg : rv O (-1) ∈ S.carrier .rv}
    (H : FixedBaseUnconditionalIntegration S neg) {A : VFCat M₀ S 0}
    (hfin : A.obj.carrier.Finite) : (rvToVFZero S (L := L) (P := P)).essImage A := by
  obtain ⟨⟨n, m, C, hC, hdim, hfib⟩⟩ := A
  change C.Finite at hfin
  rcases C.eq_empty_or_nonempty with rfl | hne
  · let U : RVObject M₀ S 0 := rvObject (∅ : Set (Fin 0 → RV0 O)) isRVSet_empty finite_empty
    have : IsEmpty ((rvToVFZero S (L := L) (P := P)).obj ⟨U⟩).obj.carrier :=
      ⟨fun x => (rvPoint_mem_lift_iff U (x.val .rv)).mp (by rw [rvPoint_rv]; exact x.property)⟩
    have h0 : DefinableRelation M₀ S.carrier
        (fun (_ : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m)))
          (_ : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin 0))) => False) := by
      unfold DefinableRelation
      simpa using SortedDefinableOver.iUnion (M := M₀) (A := S.carrier)
        (B := fun i : Fin 0 => (i.elim0 : Set (SortedAssignment (CanonicalSort O)
          (SumVariables (MixedVariables n (Fin m)) (MixedVariables 0 (Fin 0))))))
    have h0' : DefinableRelation M₀ S.carrier
        (fun (_ : SortedAssignment (CanonicalSort O) (MixedVariables 0 (Fin 0)))
          (_ : SortedAssignment (CanonicalSort O) (MixedVariables n (Fin m))) => False) := by
      unfold DefinableRelation
      simpa using SortedDefinableOver.iUnion (M := M₀) (A := S.carrier)
        (B := fun i : Fin 0 => (i.elim0 : Set (SortedAssignment (CanonicalSort O)
          (SumVariables (MixedVariables 0 (Fin 0)) (MixedVariables n (Fin m))))))
    refine ⟨⟨U⟩, ⟨(Groupoid.isoEquivHom _ _).symm ⟨Equiv.equivOfIsEmpty _ _,
      h0'.congr fun a b => ⟨False.elim, fun ⟨h, _⟩ => this.false ⟨a, h⟩⟩⟩⟩⟩
  obtain ⟨T, hT, f, hf⟩ :
      (0 : ℕ) ∈ definableMixedEmbeddingArities M₀ S.carrier (mixedTuple '' C) := by
    have := (H.leastFieldArity hC hne).1
    rwa [Nat.le_zero.mp hdim] at this
  obtain ⟨r, D, hD, e, he⟩ := exists_rvSet_equiv hC f hf
  have hDfin : D.Finite := by
    have := hfin.to_subtype
    exact finite_coe_iff.mp (Finite.of_equiv _ e)
  let U : RVObject M₀ S 0 := rvObject D hD hDfin
  exact ⟨⟨U⟩, ⟨(Groupoid.isoEquivHom _ _).symm
    ⟨(e.trans (rvEquiv (rvPoint_mem_lift_iff U)).symm).symm,
      VFCat.definable_symm _ (he.congr fun _ _ => Iff.rfl)⟩⟩⟩

/-- The lift of an object of `RV[0]` is finite. -/
theorem DegreeZero.finite_lift (U : RVObject M₀ S 0) : (ObjectLift.carrier U).Finite := by
  have := (finite_carrier U).to_subtype
  exact finite_coe_iff.mp (Finite.of_equiv _ (rvEquiv (rvPoint_mem_lift_iff U)).symm)

variable (S) in
/-- The objects of `VF[0]` with a finite set. -/
@[expose]
def VFCat.IsFinite : ObjectProperty (VFCat M₀ S 0) := fun A => A.obj.carrier.Finite

variable (S) in
/-- The inclusion `RV[0] → VF[0]`, with values in the objects with a finite set. -/
abbrev rvToVFZeroFinite : RVCat M₀ S 0 ⥤ (VFCat.IsFinite S (L := L) (P := P)).FullSubcategory :=
  ObjectProperty.lift _ (rvToVFZero S) fun U => finite_lift U.obj

variable (S) in
/-- **`RV[0]` is equivalent to `VF[0]` restricted to the objects with a finite set**, by the
inclusion `rvToVFZero`, over a base of the first paper's main theorem. -/
@[expose]
def rvZeroEquivalenceFinite {neg : rv O (-1) ∈ S.carrier .rv}
    (H : FixedBaseUnconditionalIntegration S neg) :
    RVCat M₀ S 0 ≌ (VFCat.IsFinite S (L := L) (P := P)).FullSubcategory :=
  have : (rvToVFZeroFinite S (L := L) (P := P)).EssSurj :=
    ⟨fun A => by
      obtain ⟨U, ⟨e⟩⟩ := rvToVFZero_essImage_of_finite H A.property
      exact ⟨U, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  have : (rvToVFZeroFinite S (L := L) (P := P)).IsEquivalence := {}
  (rvToVFZeroFinite S).asEquivalence

/-- A finite set of tuples in a densely ordered set has projection dimension at most `0`. -/
private theorem projectionDimensionWithBot_le_zero_of_finite {Y : Type*}
    [LinearOrder Y] [DenselyOrdered Y] [Nontrivial Y] [TopologicalSpace Y] [OrderTopology Y]
    {m : ℕ} {A : Set (Fin m → Y)} (finite : A.Finite) :
    projectionDimensionWithBot A ≤ 0 := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty h]
  apply WithBot.coe_le_coe.mpr
  apply projectionDimension_le_iff.mpr
  intro d p positive contra
  let V := interior (coordinateProjection p '' A)
  have finiteV : V.Finite := (finite.image _).subset interior_subset
  have isOpenImage := isOpenMap_eval (X := fun _ : Fin d.val => Y) ⟨0, positive⟩ V isOpen_interior
  obtain ⟨a, b, ab, sub⟩ := isOpenImage.exists_Ioo_subset (contra.image _)
  exact (Ioo_infinite ab) ((finiteV.image (Function.eval _)).subset sub)

set_option linter.style.haveILetI false in
/-- **Every object of `VF[0]` has a finite set**, over a base of the first paper's main theorem
and with unary weak o-minimality in `RV`. By Lemma 2.26 of the first paper
(`FixedBaseUnconditionalIntegration.leastFieldArity`) the set is definably equivalent to a set
`D ⊆ RV₀^r`; by Lemma 4.2 of the first paper (`FixedBaseUnconditionalIntegration.rvFiberDimension`)
`D` has the `RV`-fiber dimension `0` of the finite `RV`-fibers of the original set, and a
`0`-dimensional definable set in `RV₀^r` is finite. -/
theorem VFCat.finite_carrier {neg : rv O (-1) ∈ S.carrier .rv}
    (H : FixedBaseUnconditionalIntegration S neg)
    (tame : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀) (A : VFCat M₀ S 0) :
    A.obj.carrier.Finite := by
  letI := rvLinearOrder O hO.out
  letI := rvOrderTopology O hO.out
  letI : OrderTopology (RV0 O) := ⟨rfl⟩
  letI := rv_denselyOrdered O hO.out
  letI := (rv_noEndpoints O hO.out).1
  letI := (rv_noEndpoints O hO.out).2
  obtain ⟨⟨n, m, C, hC, hdim, hfib⟩⟩ := A
  change C.Finite
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact finite_empty
  obtain ⟨T, hT, f, hf⟩ :
      (0 : ℕ) ∈ definableMixedEmbeddingArities M₀ S.carrier (mixedTuple '' C) := by
    have := (H.leastFieldArity hC hne).1
    rwa [Nat.le_zero.mp hdim] at this
  obtain ⟨r, D, hD, e, he⟩ := exists_rvSet_equiv hC f hf
  let g : MixedGraphIso M₀ S C (rvSet D) :=
    ⟨e.trans (rvEquiv (rvPoint_mem_rvSet D)).symm, he.congr fun _ _ => Iff.rfl⟩
  have dimC : mixedRVFiberDimension (mixedTuple '' C) ≤ 0 :=
    (isLUB_rvFiberDimension _).2 (by
      rintro _ ⟨x, rfl⟩
      exact projectionDimensionWithBot_le_zero_of_finite (hfib x))
  have dimD : projectionDimensionWithBot D ≤ 0 := by
    have fiber : {t | ((Fin.elim0 : Fin 0 → K), t) ∈ mixedTuple '' rvSet D} = D := by
      ext t
      refine ⟨fun ⟨a, ha, hat⟩ => ?_, fun ht => ⟨rvPoint t, ht, rfl⟩⟩
      have : a .rv = t := congrArg Prod.snd hat
      exact this ▸ ha
    have := (isLUB_rvFiberDimension (mixedTuple '' rvSet D)).1 (mem_range_self Fin.elim0)
    rw [fiber] at this
    exact this.trans (H.rvFiberDimension g ▸ dimC)
  let Top : SortedSubstructure M₀ := ⟨fun _ => univ, fun _ _ _ => mem_univ _⟩
  have hDfin : D.Finite :=
    ((finite_of_labelProjectionDimension_le_zero (S := Top) tame
      (A := {w : labelAssignment r (CanonicalSort O) | w .rv ∈ D})
      (hD.mono fun _ => subset_univ _) dimD).image fun w => w .rv).subset
      fun t ht => ⟨rvTupleAssignment t, ht, rfl⟩
  have := hDfin.to_subtype
  exact finite_coe_iff.mp (Finite.of_equiv _ e.symm)

variable (S) in
/-- **`RV[0]` is equivalent to `VF[0]`**, by the inclusion `rvToVFZero`, over a base of the first
paper's main theorem and with unary weak o-minimality in `RV`: every object of `VF[0]` has a
finite set (`VFCat.finite_carrier`) and is therefore in the essential image
(`rvToVFZero_essImage_of_finite`). -/
@[expose]
def rvZeroEquivalenceFull {neg : rv O (-1) ∈ S.carrier .rv}
    (H : FixedBaseUnconditionalIntegration S neg)
    (tame : letI := rvLinearOrder O hO.out; UnaryRVWeakOMinimal M₀) :
    RVCat M₀ S 0 ≌ VFCat M₀ S 0 :=
  have : (rvToVFZero S (L := L) (P := P)).EssSurj :=
    ⟨fun A => rvToVFZero_essImage_of_finite H (VFCat.finite_carrier H tame A)⟩
  have : (rvToVFZero S (L := L) (P := P)).IsEquivalence := {}
  (rvToVFZero S).asEquivalence

end LeastArity

end IntegrationTCVF.Section3
