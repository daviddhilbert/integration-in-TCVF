module

public import TCVFSection3.FiniteRestriction
import all Section4.ResidueScissors

/-!
# Weights of residue objects

For an object `(U, f, ω)` of `μΓRES[k]` the *weight* of a point `u` is `ω(u) Π vrv(f(u))`,
and its *weight class* is the weight itself in degree `0` and its absolute value in `|Γ|` in
positive degree (`MuGammaRVObject.weightAt`). An isomorphism of `μΓRES[k]` preserves the weight
classes at every point: in positive degree by the identity of total weights of Definition 3.10,
in degree `0` because the exceptional set is empty. The points of a given weight class form a
definable set (`isRVSet_weightSet`): by Lemma 3.16 the object is a finite union of definable
pieces on which the volume form and the signed values of the label are constant.

For each degree `k` and weight class `t`, the Euler characteristic of the residue object formed
by the points of weight class `t` (the first paper's `ordinary : K₊ RES[*] → ℤ`) is an additive
invariant `K μΓRES[k] → ℤ` (`weightEulerLevel`), and so an additive map `K₊ μΓRES[*] → ℤ`
(`weightEuler`). These are the coefficients of the map `φ` of Notation 3.22.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

variable (O) in
/-- The weight class of `γ` in degree `k`: `γ` itself in degree `0`, and `|γ|` in positive
degree. -/
@[expose]
def weightClass (k : ℕ) (γ : SignedValueGroup O) : SignedValueGroup O :=
  if k = 0 then γ else (1, γ.2)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem weightClass_zero (γ : SignedValueGroup O) : weightClass O 0 γ = γ := by
  simp [weightClass]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem weightClass_pos {k : ℕ} (hk : 0 < k) (γ : SignedValueGroup O) :
    weightClass O k γ = (1, γ.2) := by
  simp [weightClass, hk.ne']

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem weightClass_eq_pos_iff {k : ℕ} (hk : 0 < k) {γ γ' : SignedValueGroup O} :
    weightClass O k γ = weightClass O k γ' ↔ γ.2 = γ'.2 := by
  rw [weightClass_pos hk, weightClass_pos hk]
  exact ⟨fun h => (Prod.mk.inj h).2, fun h => by rw [h]⟩

section Weights

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

/-- The weight class `ω(u) Π vrv(f(u))` of a point of an object of `μΓRV[k]`. -/
@[expose]
def MuGammaRVObject.weightAt {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (x : W.carrier) :
    SignedValueGroup O :=
  weightClass O k (W.form x * ∏ i, signedLabel O hO.out (W.label x i))

/-- The points of weight class `t`. -/
@[expose]
def MuGammaRVObject.weightSet {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (t : SignedValueGroup O) :
    Set (Fin W.arity → RV0 O) :=
  {u | ∃ h : u ∈ W.carrier, W.weightAt ⟨u, h⟩ = t}

theorem MuGammaRVObject.weightSet_subset {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (t : SignedValueGroup O) :
    W.weightSet t ⊆ W.carrier := fun _ ⟨h, _⟩ => h

theorem MuGammaRVObject.weightSet_restrict {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    (A : Set (Fin W.arity → RV0 O))
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A) (hAW : A ⊆ W.carrier)
    (t : SignedValueGroup O) :
    (W.restrict A hA hAW).weightSet t = W.weightSet t ∩ A := by
  ext u
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨⟨hAW h, ht⟩, h⟩
  · rintro ⟨⟨h, ht⟩, hA'⟩
    exact ⟨hA', ht⟩

/-- A set of `RV`-dimension less than `0` is empty. -/
theorem eq_empty_of_rvDimLT_zero {n : ℕ} {D : Set (Fin n → RV0 O)} (h : RVDimLT O D 0) :
    D = ∅ := by
  by_contra hne
  unfold RVDimLT projectionDimensionWithBot at h
  simp [hne] at h

/-- **An isomorphism of `μΓRV[k]` preserves the weight classes.** -/
theorem MuGammaRVObject.weightAt_hom {k : ℕ}
    {U V : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
    (F : FormedSet.GammaHom (canonicalStructure (L := J) O hO.out P) S U.data V.data)
    (x : U.carrier) : U.weightAt x = V.weightAt (F.toEquiv x) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    obtain ⟨B, -, hBdim, hgen⟩ := F.generic
    have hx : x.val ∉ B := by
      rw [eq_empty_of_rvDimLT_zero hBdim]
      exact Set.notMem_empty _
    obtain ⟨J', ⟨φ, D, -, -, hD⟩, hform⟩ := hgen x hx
    have hform2 : (U.form x : WithZero (SignedValueGroup O)) = V.form (F.toEquiv x) *
        signedValue O hO.out (rvJacobian O (U.label x) (V.label (F.toEquiv x)) J') := hform
    have hJ : J' = 1 := by
      rw [← hD]
      exact Matrix.det_isEmpty
    have hjac : rvJacobian O (U.label x) (V.label (F.toEquiv x)) J' = 1 := by
      rw [hJ]
      simp only [rvJacobian, Finset.univ_eq_empty, Finset.prod_empty, residueRV_one, mul_one]
      exact (mul_one ((1 : RV0 O)⁻¹)).trans (inv_one (G := RV0 O))
    rw [hjac, map_one, mul_one] at hform2
    have hform := hform2
    have hform' : U.form x = V.form (F.toEquiv x) := WithZero.coe_injective hform
    simp only [MuGammaRVObject.weightAt, weightClass_zero, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    exact hform'
  · rw [MuGammaRVObject.weightAt, MuGammaRVObject.weightAt, weightClass_eq_pos_iff hk]
    have h : (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
        ((V.form (F.toEquiv x)).2 : O.ValueGroupˣ) *
          absGammaJacobian O (U.label x) (V.label (F.toEquiv x)) := F.everywhere x
    rw [absGammaJacobian_eq_valueJacobian (label_ne_zero U.toRVObject x)
      (label_ne_zero V.toRVObject (F.toEquiv x))] at h
    have h' : (U.form x).2 = (V.form (F.toEquiv x)).2 *
        (valueJacobian O (fun i => signedLabel O hO.out (U.label x i))
          (fun i => signedLabel O hO.out (V.label (F.toEquiv x) i))).2 := by
      apply Units.ext
      rw [Units.val_mul]
      exact h
    rw [Prod.snd_mul, Prod.snd_mul, h']
    simp only [valueJacobian, Prod.snd_mul, Prod.snd_inv]
    exact mul_inv_mul_mul_cancel _ _ _

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate witness in
/-- The points of a residue object with a given weight class form a definable set. -/
theorem MuGammaRVObject.isRVSet_weightSet {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hW : W.IsResidue)
    (t : SignedValueGroup O) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S (W.weightSet t) := by
  classical
  obtain ⟨n, Q, hQ, -, hcover, hconst⟩ := exists_formLabel_partition T separate witness W hW
  let good (i : Fin n) : Prop := ∃ x : W.carrier, x.val ∈ Q i ∧ W.weightAt x = t
  have hset : W.weightSet t = ⋃ i, (if good i then Q i else ∅) := by
    ext u
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h, ht⟩
      have hu : u ∈ ⋃ i, Q i := hcover ▸ h
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      refine ⟨i, ?_⟩
      have hg : good i := ⟨⟨u, h⟩, hi, ht⟩
      simp only [hg, ↓reduceIte]
      exact hi
    · rintro ⟨i, hi⟩
      by_cases hg : good i
      · simp only [hg, ↓reduceIte] at hi
        obtain ⟨x, hx, hxt⟩ := hg
        have hu : u ∈ W.carrier := hcover ▸ mem_iUnion.mpr ⟨i, hi⟩
        refine ⟨hu, ?_⟩
        obtain ⟨hf, hl⟩ := hconst i ⟨u, hu⟩ x hi hx
        rw [← hxt]
        simp only [MuGammaRVObject.weightAt]
        rw [hf]
        congr 2
        exact Finset.prod_congr rfl fun j _ => congrFun hl j
      · simp only [hg, ↓reduceIte] at hi
        exact absurd hi (Set.notMem_empty _)
  rw [hset]
  refine isRVSet_iUnion fun i => ?_
  by_cases hg : good i
  · simp only [hg, ↓reduceIte]
    exact hQ i
  · simp only [hg, ↓reduceIte]
    have h := isRVSet_compl (isRVSet_univ (S := S) (I := Fin W.arity))
    rwa [Set.compl_univ] at h

end Weights

/-! ### The Euler characteristics of the weight parts -/

section Euler

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (ordinary : ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)

/-- The residue object of the points of weight class `t`. -/
@[expose]
def MuGammaRVObject.weightPart {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hW : W.IsResidue)
    (t : SignedValueGroup O) : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k :=
  W.restrict (W.weightSet t) (W.isRVSet_weightSet T separate witness hW t) (W.weightSet_subset t)

theorem MuGammaRVObject.weightPart_isResidue {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hW : W.IsResidue)
    (t : SignedValueGroup O) : (W.weightPart T separate witness hW t).IsResidue :=
  MuGammaRVObject.restrict_isResidue hW _ _ _

/-- The Euler characteristic of the points of weight class `t` of an object of `μΓRES[k]`. -/
@[expose]
def weightEulerObj {k : ℕ} (t : SignedValueGroup O)
    (U : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) : ℤ :=
  ordinary (residueClass (U.1.weightPart T separate witness U.2 t).toRVObject
    (U.1.weightPart_isResidue T separate witness U.2 t))

include separate witness in
/-- An isomorphism of `μΓRV[k]` restricts to a definable bijection between the points of a given
weight class. -/
theorem rvDefinablyEquivalent_weightSet {k : ℕ}
    {U V : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
    (hU : U.IsResidue)
    (F : FormedSet.GammaHom (canonicalStructure (L := J) O hO.out P) S U.data V.data)
    (t : SignedValueGroup O) :
    RVDefinablyEquivalent (canonicalStructure (L := J) O hO.out P) S.carrier
      (U.weightSet t) (V.weightSet t) := by
  have hFx (x : U.carrier) : V.weightAt (F.toEquiv x) = U.weightAt x :=
    (MuGammaRVObject.weightAt_hom F x).symm
  let e : U.weightSet t ≃ V.weightSet t :=
    { toFun := fun x => ⟨(F.toEquiv ⟨x.val, x.property.1⟩).val,
        (F.toEquiv ⟨x.val, x.property.1⟩).property, (hFx _).trans x.property.2⟩
      invFun := fun y => ⟨(F.toEquiv.symm ⟨y.val, y.property.1⟩).val,
        (F.toEquiv.symm ⟨y.val, y.property.1⟩).property, by
          have := hFx (F.toEquiv.symm ⟨y.val, y.property.1⟩)
          rw [Equiv.apply_symm_apply] at this
          exact this.symm.trans y.property.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  refine ⟨e, ?_⟩
  have hFg : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin U.arity ⊕ Fin V.arity → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ (F.toEquiv x).val = w ∘ Sum.inr} := F.definable
  have h := isRVSet_inter (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P)
    (S := S) Sum.inl (U.isRVSet_weightSet T separate witness hU t)) hFg
  unfold isRVSet at h
  convert h using 1
  ext a
  constructor
  · rintro ⟨x, hx, hex⟩
    refine ⟨show a .rv ∘ Sum.inl ∈ U.weightSet t from hx ▸ x.property, ⟨x.val, x.property.1⟩,
      hx, hex⟩
  · rintro ⟨h1, x, hx, hFx'⟩
    refine ⟨⟨a .rv ∘ Sum.inl, h1⟩, rfl, ?_⟩
    have hxx : (⟨(a .rv ∘ Sum.inl), h1.1⟩ : U.carrier) = x := Subtype.ext hx.symm
    change (F.toEquiv ⟨a .rv ∘ Sum.inl, h1.1⟩).val = a .rv ∘ Sum.inr
    rw [hxx]
    exact hFx'

theorem weightEulerObj_iso {k : ℕ} (t : SignedValueGroup O)
    {U V : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k}
    (h : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Iso U V) :
    weightEulerObj T separate witness ordinary t U = weightEulerObj T separate witness ordinary t V := by
  obtain ⟨F⟩ := h
  unfold weightEulerObj
  congr 1
  exact residue_class_iso _ _ _ _ (rvDefinablyEquivalent_weightSet T separate witness U.2 F t)

theorem weightEulerObj_empty {k : ℕ} (t : SignedValueGroup O)
    {U : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k}
    (h : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).IsEmpty U) :
    weightEulerObj T separate witness ordinary t U = 0 := by
  unfold weightEulerObj
  rw [residue_class_zero _ _ (Set.eq_empty_of_subset_empty (h ▸ U.1.weightSet_subset t)),
    map_zero]

theorem weightEulerObj_cut {k : ℕ} (t : SignedValueGroup O)
    {U V W : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k}
    (h : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).IsCut U V W) :
    weightEulerObj T separate witness ordinary t U =
      weightEulerObj T separate witness ordinary t V +
        weightEulerObj T separate witness ordinary t W := by
  obtain ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, hV, hW⟩ := h
  have hrA := MuGammaRVObject.restrict_isResidue U.2 A hA hAU
  have hrB := MuGammaRVObject.restrict_isResidue U.2 B hB hBU
  have eV := weightEulerObj_iso T separate witness ordinary t
    (U := (⟨U.1.restrict A hA hAU, hrA⟩ :
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k)) (V := V) hV
  have eW := weightEulerObj_iso T separate witness ordinary t
    (U := (⟨U.1.restrict B hB hBU, hrB⟩ :
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k)) (V := W) hW
  rw [← eV, ← eW]
  have hwA := U.1.isRVSet_weightSet T separate witness U.2 t
  have hcut := residue_class_cut (U.1.weightPart T separate witness U.2 t).toRVObject
    ((U.1.restrict A hA hAU).weightPart T separate witness hrA t).toRVObject
    ((U.1.restrict B hB hBU).weightPart T separate witness hrB t).toRVObject
    (U.1.weightPart_isResidue T separate witness U.2 t)
    ((U.1.restrict A hA hAU).weightPart_isResidue T separate witness hrA t)
    ((U.1.restrict B hB hBU).weightPart_isResidue T separate witness hrB t)
    (U.1.weightSet t ∩ A) (U.1.weightSet t ∩ B)
    (isRVSet_inter hwA hA) (isRVSet_inter hwA hB)
    (Set.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp hdisj hx.2 hx'.2)
    (by
      change U.1.weightSet t ∩ A ∪ U.1.weightSet t ∩ B = U.1.weightSet t
      rw [← Set.inter_union_distrib_left, hcov]
      exact Set.inter_eq_left.mpr (U.1.weightSet_subset t))
    (by
      change RVDefinablyEquivalent (canonicalStructure (L := J) O hO.out P) S.carrier
        (U.1.weightSet t ∩ A) ((U.1.restrict A hA hAU).weightSet t)
      rw [MuGammaRVObject.weightSet_restrict]
      exact ⟨Equiv.refl _, definable_identity_label _ S (isRVSet_inter hwA hA)⟩)
    (by
      change RVDefinablyEquivalent (canonicalStructure (L := J) O hO.out P) S.carrier
        (U.1.weightSet t ∩ B) ((U.1.restrict B hB hBU).weightSet t)
      rw [MuGammaRVObject.weightSet_restrict]
      exact ⟨Equiv.refl _, definable_identity_label _ S (isRVSet_inter hwA hB)⟩)
  unfold weightEulerObj
  rw [hcut, map_add]

/-- The Euler characteristic of the points of weight class `t`, an additive map
`K μΓRES[k] → ℤ`. -/
@[expose]
def weightEulerLevel (k : ℕ) (t : SignedValueGroup O) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Level k →+ ℤ :=
  GradedScissors.Level.lift (weightEulerObj T separate witness ordinary t)
    (fun _ _ h => weightEulerObj_iso T separate witness ordinary t h)
    (fun _ _ _ h => weightEulerObj_cut T separate witness ordinary t h)
    (fun _ h => weightEulerObj_empty T separate witness ordinary t h)

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

/-- The coefficient of `t X^k` of the map `φ` of Notation 3.22, an additive map
`K₊ μΓRES[*] → ℤ`: the degree-`k` component followed by the Euler characteristic of the points
of weight class `t`. -/
@[expose]
def weightEuler (k : ℕ) (t : SignedValueGroup O) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+ ℤ :=
  (weightEulerLevel T separate witness ordinary k t).comp
    ((DirectSum.component ℤ ℕ
      (fun m => (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Level m) k).toAddMonoidHom.comp
      ((muGammaRESProducts laws sat).toGraded.comp
        (muGammaRES (canonicalStructure (L := J) O hO.out P) S).toRing.toAddMonoidHom))

theorem weightEuler_cls {k m : ℕ} (t : SignedValueGroup O)
    (U : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj m) :
    weightEuler T separate witness ordinary laws sat k t
        ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls U) =
      if h : m = k then weightEulerObj T separate witness ordinary t (h ▸ U) else 0 := by
  change weightEulerLevel T separate witness ordinary k t (DirectSum.component ℤ ℕ
    (fun m => (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Level m) k
    ((muGammaRESProducts laws sat).toGraded
      ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).toRing
        ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls U)))) = _
  rw [GradedScissors.toRing_cls, GradedScissors.LevelProducts.toGraded_rcls,
    ← DirectSum.lof_eq_of ℤ, DirectSum.component.of]
  split_ifs with h
  · subst h
    exact GradedScissors.Level.lift_lcls _ _ _ _ U
  · exact map_zero (weightEulerLevel T separate witness ordinary k t)

end Euler

end IntegrationTCVF.Section3
