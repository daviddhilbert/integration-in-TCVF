module

public import TCVFSection3.ResidueReflections
public import TCVFSection3.GammaLift
public import TCVFSection3.Remark324Forcing
public import TCVFSection3.Restriction
public import TCVFSection3.FiberedDecomposition
public import TCVFSection3.Scaling
public import TCVFSection3.TopologyBridge
public import TCVFSection3.Remark312
public import TCVFSection3.ProductLevels
public import Section4.ResidueEulerMeasure
public import Section4.ResidueBaseValues
public import Section3.FixedBaseRVTopology
import all Section4.ResidueEulerMeasure

/-!
# `[-1]` acts as the identity on `K₊ μΓRES[k]`, `k > 0`

This is the claim of the paper before Notation 3.15. A set `V ⊆ RV^{k}` with one signed value
tuple `γ` is, after division by a point `b ∈ γ^♯` over the base, a definable set `X` of the residue
field in the positive orthant, and the orientation-reversing involution of `X` given by its cell
decomposition (`exists_orientation_reversal`) gives back an involution `Φ` of `V` with negative
normalized Jacobian outside a set of smaller dimension. With the identity label and a constant
volume form `c`, `Φ` is an isomorphism `(V, c) ≅ (V, -c)` of `μΓRV[k]`, so
`[-1] · [(V, c)] = [(V, c)]`. Every object of `μΓRES[k]` is a finite sum of such objects
(constant volume form, injective label, one signed value tuple of the labels), whence the claim.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 FirstOrder FirstOrder.Language Set Topology

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Residue coordinates in one signed value class -/

section Coordinates

variable (O) in
/-- The residue coordinates `t / b` of a tuple `t` with the signed values of `b`. -/
@[expose]
def residueCoord {n : ℕ} (b t : Fin n → RV0 O) : Fin n → Residue O :=
  fun i => rvResidue O (t i / b i)

variable (O) in
/-- The tuple `b · y` with residue coordinates `y`. -/
@[expose]
def baseScale {n : ℕ} (b : Fin n → RV0 O) (y : Fin n → Residue O) : Fin n → RV0 O :=
  fun i => b i * residueRV O (y i)

/-- A tuple with the signed values of `b` has positive residue coordinates and is recovered from
them. -/
theorem residueCoord_spec {n : ℕ} {b t : Fin n → RV0 O} (hb : ∀ i, b i ≠ 0)
    (ht : ∀ i, t i ≠ 0) (hl : ∀ i, signedLabel O hO.out (t i) = signedLabel O hO.out (b i))
    (i : Fin n) :
    0 < residueCoord O b t i ∧ baseScale O b (residueCoord O b t) i = t i := by
  have hu : unsignedValue O (t i) = unsignedValue O (b i) := by
    rw [unsignedValue_of_signedLabel O hO.out _ (ht i),
      unsignedValue_of_signedLabel O hO.out _ (hb i), hl i]
  have hrange := div_mem_residueRV_of_equal_unsignedValue O hu
  have hres : residueRV O (residueCoord O b t i) = t i / b i :=
    residueRV_rvResidue_of_mem_range O hrange
  have hdiv0 : t i / b i ≠ 0 := div_ne_zero (G₀ := RV0 O) (ht i) (hb i)
  refine ⟨?_, ?_⟩
  · rw [← isPositiveRV_residueRV_iff, hres, ← signedLabel_pos O hO.out hdiv0,
      div_eq_mul_inv (G := RV0 O), signedLabel_mul_inv O hO.out (ht i) (hb i), hl i,
      mul_inv_cancel]
    rfl
  · change b i * residueRV O (residueCoord O b t i) = t i
    rw [hres]
    exact mul_div_cancel₀ (G₀ := RV0 O) (t i) (hb i)

theorem baseScale_label {n : ℕ} {b : Fin n → RV0 O} (hb : ∀ i, b i ≠ 0) {y : Fin n → Residue O}
    (hy : ∀ i, 0 < y i) (i : Fin n) :
    baseScale O b y i ≠ 0 ∧
      signedLabel O hO.out (baseScale O b y i) = signedLabel O hO.out (b i) :=
  ⟨mul_ne_zero (hb i) (residueRV_ne_zero (hy i).ne'), signedLabel_mul_residueRV (hb i) (hy i)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem residueCoord_baseScale {n : ℕ} {b : Fin n → RV0 O} (hb : ∀ i, b i ≠ 0)
    (y : Fin n → Residue O) : residueCoord O b (baseScale O b y) = y := by
  funext i
  simp only [residueCoord, baseScale]
  rw [rv_mul_div_cancel_left O (hb i), rvResidue_residueRV]

/-! ### Normalized partial derivatives of the transferred map -/

theorem residueCoord_chart {n : ℕ} {b x : Fin n → RV0 O} (hb : ∀ i, b i ≠ 0)
    (hx : ∀ i, x i ≠ 0) (hl : ∀ i, signedLabel O hO.out (x i) = signedLabel O hO.out (b i))
    (j : Fin n) (s : Residue O) :
    residueCoord O b (normalizedChart O x (Function.update 1 j s)) =
      Function.update (residueCoord O b x) j (residueCoord O b x j * s) := by
  funext l
  have hxl : x l / b l = residueRV O (residueCoord O b x l) := by
    have := (residueCoord_spec hb hx hl l).2
    change b l * residueRV O (residueCoord O b x l) = x l at this
    rw [← this, rv_mul_div_cancel_left O (hb l)]
  simp only [residueCoord, normalizedChart]
  rw [mul_div_right_comm (α := RV0 O), hxl, ← residueRV_mul, rvResidue_residueRV]
  by_cases h : l = j
  · subst h
    simp [residueCoord]
  · simp [Function.update_of_ne h, residueCoord]

/-- The normalized partial derivatives of `t ↦ b · R(t / b)` at `x` are
`(t/b)_j / R(t/b)_i · ∂_j R_i`. -/
theorem hasNormalizedPartials_baseScale {n : ℕ} {b : Fin n → RV0 O} (hb : ∀ i, b i ≠ 0)
    (R : (Fin n → Residue O) → Fin n → Residue O) {x : Fin n → RV0 O} (hx : ∀ i, x i ≠ 0)
    (hl : ∀ i, signedLabel O hO.out (x i) = signedLabel O hO.out (b i))
    (hR : ∀ i, R (residueCoord O b x) i ≠ 0) (D : Matrix (Fin n) (Fin n) (Residue O))
    (hD : ∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt
      (fun s => R (Function.update (residueCoord O b x) j s) i) (D i j) (residueCoord O b x j)) :
    HasNormalizedPartials O (fun t => baseScale O b (R (residueCoord O b t))) x
      (Matrix.of fun i j => residueCoord O b x j / R (residueCoord O b x) i * D i j) := by
  intro i j
  set y := residueCoord O b x with hy
  have hyj : y j ≠ 0 := (residueCoord_spec hb hx hl j).1.ne'
  refine hasOrderDerivativeAt_one_congr_pos
    (g := fun s => R (Function.update y j (y j * s)) i / R y i) (fun s _ => ?_) ?_
  · simp only
    rw [residueCoord_chart hb hx hl j s]
    simp only [baseScale]
    rw [mul_div_mul_left (G₀ := RV0 O) _ _ (hb i), div_eq_mul_inv (G := RV0 O),
      ← residueRV_inv, ← residueRV_mul, rvResidue_residueRV, div_eq_mul_inv]
  · have h := (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mp
      (hD i j)).affine_change (y j)⁻¹ (R y i)⁻¹ 0 0 (inv_ne_zero hyj) (inv_ne_zero (hR i))
    convert h using 1
    · funext z
      simp only [zero_add, sub_zero, div_inv_eq_mul]
      rw [mul_comm z (y j), div_eq_inv_mul]
    · simp [hyj]
    · simp only [Matrix.of_apply]
      field_simp

/-- The determinant of the normalized Jacobian of the transferred map. -/
theorem det_normalized_baseScale {n : ℕ} (y Ry : Fin n → Residue O) (hy : ∀ j, 0 < y j)
    (hRy : ∀ i, 0 < Ry i) {D : Matrix (Fin n) (Fin n) (Residue O)} (hD : D.det < 0) :
    (Matrix.of fun i j => y j / Ry i * D i j).det < 0 := by
  have hM : (Matrix.of fun i j => y j / Ry i * D i j) =
      Matrix.diagonal (fun i => (Ry i)⁻¹) * D * Matrix.diagonal y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h1 : 0 < ∏ i, (Ry i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hRy i)
  have h2 : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hD) h2

end Coordinates

/-! ### Definability and dimension in the canonical structure -/

section Canonical

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- Dividing a coordinate by a parameter of the base is a definable relation. -/
theorem isRVSet_div_param {I : Type} (i l : I) (c : RV0 O) (hc : c ∈ S.carrier .rv) :
    isRVSet M₀ S {x : I → RV0 O | x l = x i / c} := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := RVVariables I) .rv l (rvDivTerm (rvVar (S := S) i) (.var (.inl ⟨c, hc⟩)))
  unfold isRVSet
  convert h using 1
  ext a
  change a .rv l = a .rv i / c ↔ _
  rw [Set.mem_ofPred_eq, realize_rvDivTerm]
  rfl

/-- The preimage of a definable set under division of the coordinates by parameters of the base
is definable. -/
theorem isRVSet_div_preimage {I : Type} [Finite I] {D : Set (I → RV0 O)} (hD : isRVSet M₀ S D)
    (c : I → RV0 O) (hc : ∀ i, c i ∈ S.carrier .rv) :
    isRVSet M₀ S {x : I → RV0 O | (fun i => x i / c i) ∈ D} := by
  have hgraph : isRVSet M₀ S (mapGraph (fun (x : I → RV0 O) (i : I) => x i / c i)) := by
    have := isRVSet_iInter (S := S) fun i : I =>
      isRVSet_div_param (S := S) (Sum.inl i : I ⊕ I) (Sum.inr i) (c i) (hc i)
    convert this using 1
    ext w
    simp only [mapGraph, mem_ofPred_eq, mem_iInter, funext_iff, Function.comp_apply]
  exact isRVSet_preimage hgraph hD

/-- The preimage of a definable set under multiplication of the coordinates by parameters of the
base is definable. -/
theorem isRVSet_mul_preimage {I : Type} [Finite I] {D : Set (I → RV0 O)} (hD : isRVSet M₀ S D)
    (c : I → RV0 O) (hc : ∀ i, c i ∈ S.carrier .rv) :
    isRVSet M₀ S {x : I → RV0 O | (fun i => c i * x i) ∈ D} := by
  have hmul (i l : I ⊕ I) (d : RV0 O) (hd : d ∈ S.carrier .rv) :
      isRVSet M₀ S {x : I ⊕ I → RV0 O | x l = d * x i} := by
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := RVVariables (I ⊕ I)) .rv l (rvMulTerm (.var (.inl ⟨d, hd⟩)) (rvVar (S := S) i))
    unfold isRVSet
    convert h using 1
    ext a
    change a .rv l = d * a .rv i ↔ _
    rw [Set.mem_ofPred_eq, realize_rvMulTerm]
    rfl
  have hgraph : isRVSet M₀ S (mapGraph (fun (x : I → RV0 O) (i : I) => c i * x i)) := by
    have := isRVSet_iInter (S := S) fun i : I =>
      hmul (Sum.inl i) (Sum.inr i) (c i) (hc i)
    convert this using 1
    ext w
    simp only [mapGraph, mem_ofPred_eq, mem_iInter, funext_iff, Function.comp_apply]
  exact isRVSet_preimage hgraph hD

/-- The embedded image of a residue set definable over the residues of the base is definable. -/
theorem isRVSet_embedded_base (hres : ResidueFieldQE O J) {I : Type} [Finite I]
    {D : Set (I → Residue O)} (hD : (residueRV O ⁻¹' S.carrier .rv).Definable J D) :
    isRVSet M₀ S (embeddedResidueSet O D) := by
  obtain ⟨T, hT, F, qe, only, terms⟩ := hres
  exact fixedBase_embedded_residue_definable O hO.out P qe S only _ (fun _ h => h) D hD terms

/-- An embedded residue set with empty interior has empty interior in `RV`. -/
theorem interior_embeddedResidueSet_eq_empty {n : ℕ} {D : Set (Fin n → Residue O)}
    (hD : interior D = ∅) (hpos : ∀ y ∈ D, ∀ i, y i ≠ 0) :
    interior (embeddedResidueSet O D) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hxD := interior_subset hx
  rw [embeddedResidueSet_eq_image] at hxD
  obtain ⟨a, ha, rfl⟩ := hxD
  have := (mem_embedded_residue_interior_iff O hO.out (hpos a ha) D).mp hx
  exact (Set.eq_empty_iff_forall_notMem.mp hD) a
    (by rwa [residueTopology_eq_residueOrderTopology])

/-- Division of the coordinates by nonzero elements is a homeomorphism of `RV^n`. -/
@[expose]
def rvDivHomeomorph {n : ℕ} (c : Fin n → RV0 O) (hc : ∀ i, c i ≠ 0) :
    (Fin n → RV0 O) ≃ₜ (Fin n → RV0 O) where
  toFun x i := x i / c i
  invFun x i := x i * c i
  left_inv x := funext fun i => div_mul_cancel₀ (G₀ := RV0 O) (x i) (hc i)
  right_inv x := funext fun i => by
    change x i * c i / c i = x i
    rw [mul_comm (G := RV0 O)]
    exact rv_mul_div_cancel_left O (hc i) (x i)
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    have happ : Continuous (fun x : Fin n → RV0 O => x i) := continuous_apply i
    have h := (continuous_rv_mul (O := O) (inv_ne_zero (G₀ := RV0 O) (hc i))).comp happ
    convert h using 1
    funext x
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv (G := RV0 O), mul_comm (G := RV0 O)]
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    have happ : Continuous (fun x : Fin n → RV0 O => x i) := continuous_apply i
    have h := (continuous_rv_mul (O := O) (hc i)).comp happ
    convert h using 1
    funext x
    simp only [Function.comp_apply]
    rw [mul_comm (G := RV0 O)]

/-- A set whose quotient by a tuple of nonzero elements has empty interior has empty
interior. -/
theorem interior_div_preimage_eq_empty {n : ℕ} {D : Set (Fin n → RV0 O)} (hD : interior D = ∅)
    (c : Fin n → RV0 O) (hc : ∀ i, c i ≠ 0) :
    interior {x : Fin n → RV0 O | (fun i => x i / c i) ∈ D} = ∅ := by
  have h := (rvDivHomeomorph c hc).preimage_interior D
  change (rvDivHomeomorph c hc) ⁻¹' interior D = interior ((rvDivHomeomorph c hc) ⁻¹' D) at h
  rw [hD, preimage_empty] at h
  exact h.symm

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
/-- `MuGammaRVObject.isomorphic_of_graph` with an additional definable exceptional set of
dimension less than `k`. -/
theorem MuGammaRVObject.isomorphic_of_graph_off {k : ℕ} (U V : MuGammaRVObject M₀ S k)
    (F : U.carrier ≃ V.carrier)
    (hF : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : U.carrier => (F x).val))
    (φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hlabel : ∀ x, (V.label (F x) : Fin k → RV0 O) = φ (U.label x))
    (Bx : Set (Fin U.arity → RV0 O)) (hBx : isRVSet M₀ S Bx) (hBxk : RVDimLT O Bx k)
    (D : U.carrier → Matrix (Fin k) (Fin k) (Residue O)) (s : U.carrier → ℤˣ)
    (hD : ∀ x : U.carrier, x.val ∉ labelBoundary U.toRVObject → x.val ∉ Bx →
      HasNormalizedPartials O φ (U.label x) (D x))
    (hdet : ∀ x : U.carrier, x.val ∉ labelBoundary U.toRVObject → x.val ∉ Bx →
      signedValue O hO.out (residueRV O (D x).det) = signElement O (s x))
    (hω : ∀ x : U.carrier, U.form x = V.form (F x) *
      valueJacobian O (fun i => signedLabel O hO.out (U.label x i))
        (fun i => signedLabel O hO.out (V.label (F x) i)) * signElement O (s x)) :
    U.Isomorphic V := by
  refine ⟨⟨F, hF, ⟨labelBoundary U.toRVObject ∪ Bx,
    SortedDefinableOver.union (isRVSet_labelBoundary _) hBx,
    rvDimLT_union laws (isRVSet_labelBoundary _) hBx (rvDimLT_labelBoundary laws sat _) hBxk,
    fun x hx => ⟨(D x).det, ?_, ?_⟩⟩, fun x => ?_⟩⟩
  · have hx1 : x.val ∉ labelBoundary U.toRVObject := fun h => hx (Or.inl h)
    have hx2 : x.val ∉ Bx := fun h => hx (Or.inr h)
    exact hasNormalizedJacobian_of_graph (fun y : U.carrier => (U.label y : Fin k → RV0 O))
      (fun y => (V.label (F y) : Fin k → RV0 O)) φ hlabel x
      (label_mem_interior U.toRVObject x hx1) (hD x hx1 hx2)
  · have hx1 : x.val ∉ labelBoundary U.toRVObject := fun h => hx (Or.inl h)
    have hx2 : x.val ∉ Bx := fun h => hx (Or.inr h)
    change (U.form x : WithZero (SignedValueGroup O)) = V.form (F x) *
      signedValue O hO.out (rvJacobian O (U.label x) (V.label (F x)) _)
    rw [signedValue_rvJacobian, gammaJacobian_eq_valueJacobian
      (label_ne_zero U.toRVObject x) (label_ne_zero V.toRVObject (F x)), hdet x hx1 hx2, hω x,
      WithZero.coe_mul, WithZero.coe_mul, mul_assoc]
  · change (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((V.form (F x)).2 : O.ValueGroupˣ) * absGammaJacobian O (U.label x) (V.label (F x))
    rw [absGammaJacobian_eq_valueJacobian (label_ne_zero U.toRVObject x)
      (label_ne_zero V.toRVObject (F x)), hω x, Prod.snd_mul, Prod.snd_mul, signElement_snd,
      mul_one, Units.val_mul]

end Canonical

/-! ### The isomorphism `(V, c) ≅ (V, -c)` on one signed value class -/

section OneClass

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem signTypeUnitToInt_neg_one : signTypeUnitToInt (-1) = -1 := by
  unfold signTypeUnitToInt
  decide

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem valueJacobian_self {n : ℕ} (α : Fin n → SignedValueGroup O) : valueJacobian O α α = 1 :=
  inv_mul_cancel _

include laws sat hres trace cells smooth in
/-- A definable set `V ⊆ RV^{n+1}` with the signed values of a tuple `b` over the base, with the
identity label and a constant volume form `c`, is isomorphic to `V` with the volume form `-c`. -/
theorem ofSet_isomorphic_negForm {n : ℕ} {V : Set (Fin (n + 1) → RV0 O)}
    (hV : isRVSet (canonicalStructure (L := J) O hO.out P) S V) (hnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (b : Fin (n + 1) → RV0 O) (hb : ∀ i, b i ∈ S.carrier .rv) (hb0 : ∀ i, b i ≠ 0)
    (hVb : ∀ t ∈ V, ∀ i, signedLabel O hO.out (t i) = signedLabel O hO.out (b i))
    (c : SignedValueGroup O)
    (hc : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin (n + 1) ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
        signedValue O hO.out (w (.inr 0)) = (fun _ => c) (w ∘ Sum.inl)})
    (hc' : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin (n + 1) ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
        signedValue O hO.out (w (.inr 0)) =
          (fun _ => c * signElement O (-1)) (w ∘ Sum.inl)}) :
    (MuGammaRVObject.ofSet V hV hnz (fun _ => c) hc).Isomorphic
      (MuGammaRVObject.ofSet V hV hnz (fun _ => c * signElement O (-1)) hc') := by
  classical
  obtain ⟨T, hT, F, qe, only, terms⟩ := id hres
  let X : Set (Fin (n + 1) → Residue O) := {y | baseScale O b y ∈ V}
  have hXdef : (residueRV O ⁻¹' S.carrier .rv).Definable J X :=
    trace _ (isRVSet_mul_preimage hV b hb)
  have hcoord (t : Fin (n + 1) → RV0 O) (ht : t ∈ V) : baseScale O b (residueCoord O b t) = t :=
    funext fun i => (residueCoord_spec hb0 (hnz t ht) (hVb t ht) i).2
  have hXpos : ∀ y ∈ X, ∀ i, 0 < y i := by
    intro y hy i
    have := (residueCoord_spec hb0 (hnz _ hy) (hVb _ hy) i).1
    rwa [residueCoord_baseScale hb0] at this
  obtain ⟨R, m, Eset, hRX, hRR, hRgraph, hE, hRpart⟩ :=
    exists_orientation_reversal F terms cells smooth X hXdef hXpos
  let Φ : (Fin (n + 1) → RV0 O) → Fin (n + 1) → RV0 O :=
    fun t => baseScale O b (R (residueCoord O b t))
  have hyX (t : Fin (n + 1) → RV0 O) (ht : t ∈ V) : residueCoord O b t ∈ X := by
    change baseScale O b (residueCoord O b t) ∈ V
    rw [hcoord t ht]
    exact ht
  have hΦV (t : Fin (n + 1) → RV0 O) (ht : t ∈ V) : Φ t ∈ V := hRX _ (hyX t ht)
  have hΦΦ (t : Fin (n + 1) → RV0 O) (ht : t ∈ V) : Φ (Φ t) = t := by
    change baseScale O b (R (residueCoord O b (baseScale O b (R (residueCoord O b t))))) = t
    rw [residueCoord_baseScale hb0, hRR _ (hyX t ht), hcoord t ht]
  let Fe : V ≃ V :=
    { toFun := fun t => ⟨Φ t, hΦV t t.2⟩
      invFun := fun t => ⟨Φ t, hΦV t t.2⟩
      left_inv := fun t => Subtype.ext (hΦΦ t t.2)
      right_inv := fun t => Subtype.ext (hΦΦ t t.2) }
  -- the graph of `Φ` on `V`
  let GR : Set (Fin (n + 1) ⊕ Fin (n + 1) → Residue O) :=
    {u | u ∘ Sum.inl ∈ X ∧ ∀ j, u (Sum.inr j) = R (u ∘ Sum.inl) j}
  have hGR := isRVSet_div_preimage (isRVSet_embedded_base hres hRgraph) (Sum.elim b b)
    (fun l => by cases l <;> exact hb _)
  have hdivb (t : Fin (n + 1) → RV0 O) (ht : t ∈ V) (i : Fin (n + 1)) :
      t i / b i = residueRV O (residueCoord O b t i) := by
    have := congrFun (hcoord t ht) i
    change b i * residueRV O (residueCoord O b t i) = t i at this
    rw [← this, rv_mul_div_cancel_left O (hb0 i)]
  have hF : SortedDefinableOver (canonicalStructure (L := J) O hO.out P) S.carrier
      (rvGraph (X := CanonicalSort O) fun x : V => (Fe x).val) := by
    have h := isRVSet_inter (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P)
      (S := S) Sum.inl hV) hGR
    unfold isRVSet at h
    convert h using 1
    ext a
    simp only [rvGraph, mem_ofPred_eq, mem_inter_iff, embeddedResidueSet_eq_image, mem_image]
    constructor
    · rintro ⟨x, hx, hFx⟩
      refine ⟨hx ▸ x.property, Sum.elim (residueCoord O b x.val) (R (residueCoord O b x.val)),
        ⟨?_, fun j => rfl⟩, ?_⟩
      · exact hyX x.val x.property
      · funext l
        cases l with
        | inl i =>
          simp only [Function.comp_apply, Sum.elim_inl]
          rw [← hdivb x.val x.property i, hx]
          rfl
        | inr j =>
          simp only [Function.comp_apply, Sum.elim_inr]
          have := congrFun hFx j
          change Φ x.val j = a .rv (Sum.inr j) at this
          rw [← this]
          change residueRV O (R (residueCoord O b x.val) j) =
            b j * residueRV O (R (residueCoord O b x.val) j) / b j
          rw [rv_mul_div_cancel_left O (hb0 j)]
    · rintro ⟨hV', u, ⟨hu1, hu2⟩, hu⟩
      have hinl (i : Fin (n + 1)) : a .rv (Sum.inl i) / b i = residueRV O (u (Sum.inl i)) := by
        have := congrFun hu (Sum.inl i)
        simp only [Function.comp_apply, Sum.elim_inl] at this
        exact this.symm
      have hinr (j : Fin (n + 1)) : a .rv (Sum.inr j) / b j = residueRV O (u (Sum.inr j)) := by
        have := congrFun hu (Sum.inr j)
        simp only [Function.comp_apply, Sum.elim_inr] at this
        exact this.symm
      have hres' : residueCoord O b (a .rv ∘ Sum.inl) = u ∘ Sum.inl := by
        funext i
        change rvResidue O (a .rv (Sum.inl i) / b i) = u (Sum.inl i)
        rw [hinl i, rvResidue_residueRV]
      refine ⟨⟨a .rv ∘ Sum.inl, hV'⟩, rfl, ?_⟩
      funext j
      change b j * residueRV O (R (residueCoord O b (a .rv ∘ Sum.inl)) j) = a .rv (Sum.inr j)
      rw [hres', ← hu2 j, ← hinr j]
      exact mul_div_cancel₀ (G₀ := RV0 O) _ (hb0 j)
  -- the exceptional set
  let Bx : Set (Fin (n + 1) → RV0 O) :=
    ⋃ i, {t | (fun l => t l / b l) ∈ embeddedResidueSet O (Eset i ∩ X)}
  have hBxi (i : Fin m) : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {t : Fin (n + 1) → RV0 O | (fun l => t l / b l) ∈ embeddedResidueSet O (Eset i ∩ X)} :=
    isRVSet_div_preimage (isRVSet_embedded_base hres ((hE i).1.inter hXdef)) b hb
  have hBx : isRVSet (canonicalStructure (L := J) O hO.out P) S Bx := isRVSet_iUnion hBxi
  have hBxk : RVDimLT O Bx (n + 1) := by
    refine rvDimLT_iUnion laws _ hBxi fun i => rvDimLT_of_interior_eq_empty ?_
    refine interior_div_preimage_eq_empty ?_ b hb0
    refine interior_embeddedResidueSet_eq_empty ?_ fun y hy j => (hXpos y hy.2 j).ne'
    exact eq_empty_of_subset_empty ((hE i).2 ▸ interior_mono inter_subset_left)
  -- the matrices
  let good (x : V) : Prop := ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) (Residue O),
    (∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt
      (fun t => R (Function.update (residueCoord O b x.val) j t) i) (D i j)
      (residueCoord O b x.val j)) ∧ D.det < 0
  let Dm : V → Matrix (Fin (n + 1)) (Fin (n + 1)) (Residue O) := fun x =>
    if h : good x then Matrix.of fun i j => residueCoord O b x.val j /
      R (residueCoord O b x.val) i * h.choose i j else 1
  have hgood (x : V) (hx : x.val ∉ Bx) : good x := by
    refine hRpart _ (hyX x.val x.property) fun i hi => hx (mem_iUnion.mpr ⟨i, ?_⟩)
    rw [embeddedResidueSet_eq_image]
    refine ⟨residueCoord O b x.val, ⟨hi, hyX x.val x.property⟩, ?_⟩
    funext l
    exact (hdivb x.val x.property l).symm
  have hRpos (x : V) (i : Fin (n + 1)) : 0 < R (residueCoord O b x.val) i :=
    hXpos _ (hRX _ (hyX x.val x.property)) i
  refine MuGammaRVObject.isomorphic_of_graph_off laws sat _ _ Fe hF Φ (fun x => rfl) Bx hBx hBxk
    Dm (fun _ => -1) (fun x _ hx => ?_) (fun x _ hx => ?_) (fun x => ?_)
  · have h := hgood x hx
    change HasNormalizedPartials O Φ x.val (Dm x)
    simp only [Dm, h, ↓reduceDIte]
    exact hasNormalizedPartials_baseScale hb0 R (hnz x.val x.property) (hVb x.val x.property)
      (fun i => (hRpos x i).ne') _ h.choose_spec.1
  · have h := hgood x hx
    have hdet : (Dm x).det < 0 := by
      simp only [Dm, h, ↓reduceDIte]
      exact det_normalized_baseScale _ _
        (fun j => (residueCoord_spec hb0 (hnz x.val x.property) (hVb x.val x.property) j).1)
        (hRpos x) h.choose_spec.2
    rw [signedValue_residueRV_of_ne_zero hdet.ne]
    simp only [not_lt.mpr hdet.le, ↓reduceIte, signTypeUnitToInt_neg_one]
  · change c = c * signElement O (-1) *
      valueJacobian O (fun i => signedLabel O hO.out (x.val i))
        (fun i => signedLabel O hO.out (Φ x.val i)) * signElement O (-1)
    have hlab : (fun i => signedLabel O hO.out (Φ x.val i)) =
        fun i => signedLabel O hO.out (x.val i) := by
      funext i
      rw [(baseScale_label hb0 (hRpos x) i).2, hVb x.val x.property i]
    have hvj : valueJacobian O (fun i => signedLabel O hO.out (x.val i))
        (fun i => signedLabel O hO.out (Φ x.val i)) = 1 :=
      (congrArg (valueJacobian O (fun i => signedLabel O hO.out (x.val i))) hlab).trans
        (valueJacobian_self _)
    calc c = c * signElement O (-1) * 1 * signElement O (-1) := by
          rw [mul_one, mul_assoc, signElement_mul_self, mul_one]
      _ = _ := by
          congr 2
          exact hvj.symm

end OneClass

/-! ### Objects of `μΓRES` with the volume form multiplied by `-1` -/

section NegForm

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (neg : rv O (-1) ∈ S.carrier .rv)

theorem signedValue_rv_neg_one :
    signedValue O hO.out (rv O (-1)) = (signElement O (-1) : WithZero (SignedValueGroup O)) := by
  rw [← signedLabel_rv_neg_one, signedLabel_coe O hO.out rv_neg_one_ne_zero]

include neg in
/-- The volume form multiplied by `-1` is definable. -/
theorem negForm_graph {k : ℕ} (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) :
    SortedDefinableOver (canonicalStructure (L := J) O hO.out P) S.carrier
      (gammaGraph (fun x : W.carrier => W.form x * signElement O (-1))) := by
  have hG : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin W.arity ⊕ Fin 1 → RV0 O | ∃ x : W.carrier, x.val = w ∘ Sum.inl ∧
        signedValue O hO.out (w (.inr 0)) = W.form x} := W.form_graph
  have hone : rv O (-1) * rv O (-1) ∈ S.carrier .rv := mul_mem_base neg neg
  have hsq : rv O (-1) * rv O (-1) = (1 : RV0 O) := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  rw [hsq] at hone
  have h := isRVSet_mul_preimage hG (Sum.elim (fun _ => (1 : RV0 O)) (fun _ => rv O (-1)))
    (fun l => by cases l <;> simp [hone, neg])
  unfold isRVSet at h
  convert h using 1
  ext a
  simp only [mem_ofPred_eq]
  change (∃ x : W.carrier, x.val = a .rv ∘ Sum.inl ∧
      signedValue O hO.out (a .rv (.inr 0)) = ((W.form x * signElement O (-1) : SignedValueGroup O) :
        WithZero (SignedValueGroup O))) ↔ _
  have hl : (fun l => Sum.elim (fun _ => (1 : RV0 O)) (fun _ => rv O (-1)) l * a .rv l) ∘
      Sum.inl = a .rv ∘ Sum.inl := by
    funext i
    exact one_mul (a .rv (Sum.inl i))
  have hr : (fun l => Sum.elim (fun _ => (1 : RV0 O)) (fun _ => rv O (-1)) l * a .rv l)
      (Sum.inr 0) = rv O (-1) * a .rv (Sum.inr 0) := rfl
  simp only [hl, hr, map_mul, signedValue_rv_neg_one]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  have he : (signElement O (-1) : WithZero (SignedValueGroup O)) *
      (signElement O (-1) : WithZero (SignedValueGroup O)) = 1 := by
    rw [← WithZero.coe_mul, signElement_mul_self, WithZero.coe_one]
  rw [WithZero.coe_mul]
  constructor
  · intro h
    rw [h, ← mul_assoc, mul_comm _ (W.form x : WithZero (SignedValueGroup O)), mul_assoc, he,
      mul_one]
  · intro h
    rw [← one_mul (signedValue O hO.out (a .rv (Sum.inr 0))), ← he, mul_assoc, h,
      mul_comm (signElement O (-1) : WithZero (SignedValueGroup O))]

/-- The object `(U, f, -ω)`. -/
@[expose]
def MuGammaRVObject.negForm {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) :
    MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k where
  toRVObject := W.toRVObject
  form x := W.form x * signElement O (-1)
  form_graph := negForm_graph neg W

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
/-- `[-1] × U ≅ (U, -ω)`, after identifying `0 + k` with `k`. -/
theorem minusOnePoint_prod_isomorphic {k : ℕ}
    (X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) :
    (((minusOnePoint neg).prod X).relabel (finCongr (Nat.zero_add k))).Isomorphic
      (X.negForm neg) := by
  let τ : Fin X.arity ≃ Fin (0 + X.arity) := finCongr (Nat.zero_add X.arity).symm
  have hcoord (x : Fin (0 + X.arity) → RV0 O) : x ∘ finSumFinEquiv ∘ Sum.inr = x ∘ τ := by
    funext i
    simp only [Function.comp_apply]
    congr 1
    ext
    simp [τ]
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ τ (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · have e := congrArg (· ∈ X.carrier) (hcoord x)
    exact ⟨fun h => e.mp h.2, fun h => ⟨mem_univ _, e.mpr h⟩⟩
  · have hx : (⟨x.val ∘ τ, by exact (congrArg (· ∈ X.carrier) (hcoord x.val)).mp x.property.2⟩ :
        X.carrier) = ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ :=
      Subtype.ext (hcoord x.val).symm
    funext i
    change X.label ⟨x.val ∘ τ, _⟩ i = Sum.elim (fun j : Fin 0 => j.elim0)
      (X.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, _⟩)
      (finSumFinEquiv.symm ((finCongr (Nat.zero_add k)).symm ((1 : Equiv.Perm (Fin k)) i)))
    rw [Equiv.Perm.one_apply, finSumFinEquiv_symm_zero_add, Sum.elim_inr, Equiv.apply_symm_apply,
      hx]
  · have hx : (⟨x.val ∘ τ, by exact (congrArg (· ∈ X.carrier) (hcoord x.val)).mp x.property.2⟩ :
        X.carrier) = ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ :=
      Subtype.ext (hcoord x.val).symm
    change signedLabel O hO.out (rv O (((-1 : ℤˣ) : ℤ) : K)) *
        X.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, _⟩ =
      X.form ⟨x.val ∘ τ, _⟩ * signElement O (-1) * signElement O (Equiv.Perm.sign 1)
    rw [hx, Equiv.Perm.sign_one, map_one, mul_one, signedLabel_signRep, mul_comm]

include laws sat in
/-- Composing the label with a cast between equal degrees does not change the class in
`K₊ μΓRES`. -/
theorem cls_res_relabel_cast {m n : ℕ} (h : m = n)
    (U : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S m) (hU : U.IsResidue)
    (hU' : (U.relabel (finCongr h)).IsResidue) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨U.relabel (finCongr h), hU'⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj n) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨U, hU⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj m) := by
  subst h
  apply GradedScissors.cls_eq_of_iso (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun x => funext fun j => ?_) (fun x => ?_)
  · rfl
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    rfl

theorem MuGammaRVObject.minusOnePoint_isResidue :
    (minusOnePoint (S := S) neg).IsResidue := by
  refine (rvObject_isResidue_iff _ _ _ _).mpr
    ((Set.finite_singleton (fun i : Fin 0 => i.elim0)).subset ?_)
  rintro _ ⟨x, rfl⟩
  exact funext fun i => i.elim0

include laws sat in
/-- `[-1] · [(U, ω)] = [(U, -ω)]` in `K₊ μΓRES[*]`. -/
theorem cls_res_minusOne_mul {k : ℕ}
    (X : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hX : X.IsResidue) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj 0) *
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨X, hX⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨X.negForm neg, hX⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) := by
  have hprod : ((minusOnePoint neg).prod X).IsResidue :=
    MuGammaRVObject.prod_isResidue (MuGammaRVObject.minusOnePoint_isResidue neg) hX
  rw [← GradedScissors.cls_eq_mul (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    (U := ⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩) (V := ⟨X, hX⟩)
    (W := ⟨(minusOnePoint neg).prod X, hprod⟩)
    (MuGammaRVObject.isomorphic_refl laws sat ((minusOnePoint neg).prod X)),
    ← cls_res_relabel_cast laws sat (Nat.zero_add k) _ hprod hprod]
  exact GradedScissors.cls_eq_of_iso (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    (minusOnePoint_prod_isomorphic neg laws sat X)

end NegForm

/-! ### Objects with an injective label and a constant volume form -/

section LabelImage

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

/-- The image of the label, with the volume form `vrv` of the form graph. -/
theorem isRVSet_labelImage_form {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (c : SignedValueGroup O)
    (hc : ∀ x, W.form x = c) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ range (fun x : W.carrier =>
        (W.label x : Fin k → RV0 O)) ∧ signedValue O hO.out (w (.inr 0)) = (fun _ => c) (w ∘ Sum.inl)} := by
  have hG : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin W.arity ⊕ Fin 1 → RV0 O | ∃ x : W.carrier, x.val = w ∘ Sum.inl ∧
        signedValue O hO.out (w (.inr 0)) = W.form x} := W.form_graph
  have hL : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin W.arity ⊕ Fin k → RV0 O | ∃ x : W.carrier, x.val = w ∘ Sum.inl ∧
        W.label x = w ∘ Sum.inr} := W.graph
  -- coordinates: the label and the form value first, the point of the carrier last
  have h1 := isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (Sum.elim (Sum.inr : Fin W.arity → (Fin k ⊕ Fin 1) ⊕ Fin W.arity)
      (fun _ => Sum.inl (Sum.inr 0))) hG
  have h2 := isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (Sum.elim (Sum.inr : Fin W.arity → (Fin k ⊕ Fin 1) ⊕ Fin W.arity)
      (fun i => Sum.inl (Sum.inl i))) hL
  have h := isRVSet_project (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (isRVSet_inter h1 h2)
  convert h using 1
  ext w
  simp only [mem_ofPred_eq, mem_range, mem_inter_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, hv⟩
    refine ⟨x.val, ⟨x, ?_, ?_⟩, ⟨x, ?_, ?_⟩⟩
    · funext i
      rfl
    · simp only [Function.comp_apply, Sum.elim_inr, Sum.elim_inl]
      rw [hv, hc]
    · funext i
      rfl
    · exact hx.trans (funext fun i => rfl)
  · rintro ⟨y, ⟨x, hx, hv⟩, ⟨x', hx', hl⟩⟩
    have hxy : x.val = y := hx.trans (funext fun i => rfl)
    have hx'y : x'.val = y := hx'.trans (funext fun i => rfl)
    have hxx : x = x' := Subtype.ext (hxy.trans hx'y.symm)
    subst hxx
    refine ⟨⟨x, ?_⟩, ?_⟩
    · rw [hl]
      rfl
    · simp only [Function.comp_apply, Sum.elim_inr, Sum.elim_inl] at hv
      rw [hv, hc]

include laws sat in
/-- An object with an injective label and a constant volume form `c` is isomorphic to the image of
its label with the identity label and the volume form `c`. -/
theorem isomorphic_ofSet_labelImage {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k)
    (hinj : Function.Injective fun x : W.carrier => (W.label x : Fin k → RV0 O))
    (c : SignedValueGroup O) (hc : ∀ x, W.form x = c) :
    W.Isomorphic (MuGammaRVObject.ofSet (range fun x : W.carrier => (W.label x : Fin k → RV0 O))
      (definable_range_of_rvGraph W.label W.graph)
      (by rintro _ ⟨x, rfl⟩ i; exact label_ne_zero W.toRVObject x i)
      (fun _ => c) (isRVSet_labelImage_form W c hc)) := by
  let Fe : W.carrier ≃ range (fun x : W.carrier => (W.label x : Fin k → RV0 O)) :=
    Equiv.ofInjective _ hinj
  refine MuGammaRVObject.isomorphic_of_graph laws sat _ _ Fe W.graph id (fun x => rfl)
    (fun _ => 1) (fun _ => 1) (fun x _ => ?_) (fun x _ => ?_) (fun x => ?_)
  · have h := hasNormalizedPartials_perm O (label_ne_zero W.toRVObject x) (1 : Equiv.Perm (Fin k))
    have hid : (fun y : Fin k → RV0 O => y ∘ ⇑(1 : Equiv.Perm (Fin k))) = id := rfl
    rw [hid, Matrix.permMatrix_one] at h
    exact h
  · rw [Matrix.det_one, residueRV_one, map_one, map_one]
    rfl
  · change W.form x = c * valueJacobian O (fun i => signedLabel O hO.out (W.label x i))
      (fun i => signedLabel O hO.out (W.label x i)) * signElement O 1
    rw [valueJacobian_self, map_one, mul_one, mul_one, hc]

end LabelImage

/-! ### Pieces with a constant volume form and one signed value tuple of the labels -/

section Pieces

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

/-- The volume form and the signed values of the labels, as a set in `RV^n × Γ^{k+1}`. -/
@[expose]
def formLabelSet {k : ℕ} (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) :
    Set ((Fin W.arity → RV0 O) × (Fin (k + 1) → SignedValueGroup O)) :=
  {p | ∃ h : p.1 ∈ W.carrier, p.2 =
    Fin.cons (W.form ⟨p.1, h⟩) (fun i => signedLabel O hO.out (W.label ⟨p.1, h⟩ i))}

theorem isRVSet_formLabelSet {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (mixedValuePullback O hO.out (formLabelSet W)) := by
  have hG : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin W.arity ⊕ Fin 1 → RV0 O | ∃ x : W.carrier, x.val = w ∘ Sum.inl ∧
        signedValue O hO.out (w (.inr 0)) = W.form x} := W.form_graph
  have hL : isRVSet (canonicalStructure (L := J) O hO.out P) S
      {w : Fin W.arity ⊕ Fin k → RV0 O | ∃ x : W.carrier, x.val = w ∘ Sum.inl ∧
        W.label x = w ∘ Sum.inr} := W.graph
  let ι : Type := Fin W.arity ⊕ Fin (k + 1)
  have h1 := isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (Sum.elim (fun i => Sum.inl (Sum.inl i) : Fin W.arity → ι ⊕ Fin k)
      (fun _ => Sum.inl (Sum.inr 0))) hG
  have h2 := isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (Sum.elim (fun i => Sum.inl (Sum.inl i) : Fin W.arity → ι ⊕ Fin k) Sum.inr) hL
  have h3 := isRVSet_iInter (S := S) fun i : Fin k =>
    isRVSet_signedValue_eq (S := S) (Sum.inl (Sum.inr i.succ) : ι ⊕ Fin k) (Sum.inr i)
  have h := isRVSet_project (M := canonicalStructure (L := J) O hO.out P) (S := S)
    (isRVSet_inter (isRVSet_inter h1 h2) h3)
  convert h using 1
  ext w
  rw [mem_mixedValuePullback_iff]
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hnz, hx, heq⟩
    let x : W.carrier := ⟨w ∘ Sum.inl, hx⟩
    refine ⟨W.label x, ⟨⟨x, rfl, ?_⟩, ⟨x, rfl, rfl⟩⟩, fun i => ?_⟩
    · have h0 := congrFun heq 0
      simp only [Function.comp_apply, Fin.cons_zero] at h0
      change signedValue O hO.out (w (Sum.inr 0)) = _
      rw [← signedLabel_coe O hO.out (hnz 0), h0]
    · have hi := congrFun heq i.succ
      simp only [Function.comp_apply, Fin.cons_succ] at hi
      change signedValue O hO.out (w (Sum.inr i.succ)) = signedValue O hO.out (W.label x i)
      rw [← signedLabel_coe O hO.out (hnz _), ← signedLabel_coe O hO.out
        (label_ne_zero W.toRVObject x i), hi]
  · rintro ⟨u, ⟨⟨x, hx, hv⟩, ⟨x', hx', hl⟩⟩, hs⟩
    have hxw : x.val = w ∘ Sum.inl := hx.trans (funext fun i => rfl)
    have hxx : x = x' := Subtype.ext (hxw.trans (hx'.trans (funext fun i => rfl)).symm)
    subst hxx
    have hu : W.label x = u := hl.trans (funext fun i => rfl)
    have hv' : signedValue O hO.out (w (Sum.inr 0)) = W.form x := hv
    have hnz0 : w (Sum.inr 0) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hv'
      exact WithZero.zero_ne_coe hv'
    have hs' (i : Fin k) : signedValue O hO.out (w (Sum.inr i.succ)) =
        signedValue O hO.out (W.label x i) := by
      rw [hu]
      exact hs i
    have hnzs (i : Fin k) : w (Sum.inr i.succ) ≠ 0 := by
      intro h0
      have := hs' i
      rw [h0, map_zero, ← signedLabel_coe O hO.out (label_ne_zero W.toRVObject x i)] at this
      exact WithZero.zero_ne_coe this
    have hmem : w ∘ Sum.inl ∈ W.carrier := hxw ▸ x.property
    refine ⟨fun j => Fin.cases hnz0 hnzs j, hmem, funext fun j => ?_⟩
    have hxx' : (⟨w ∘ Sum.inl, hmem⟩ : W.carrier) = x := Subtype.ext hxw.symm
    rw [hxx']
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Function.comp_apply, Fin.cons_zero]
      apply WithZero.coe_injective
      rw [signedLabel_coe O hO.out hnz0, hv']
    · simp only [Function.comp_apply, Fin.cons_succ]
      apply WithZero.coe_injective
      rw [signedLabel_coe O hO.out (hnzs i), hs' i,
        signedLabel_coe O hO.out (label_ne_zero W.toRVObject x i)]

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate witness in
/-- **Lemma 3.16** for the volume form and the signed values of the labels: an object of
`μΓRES[k]` has a definable finite partition on whose pieces both are constant. -/
theorem exists_formLabel_partition {k : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hW : W.IsResidue) :
    ∃ (n : ℕ) (Q : Fin n → Set (Fin W.arity → RV0 O)),
      (∀ i, isRVSet (canonicalStructure (L := J) O hO.out P) S (Q i)) ∧
      (Pairwise fun i j => Disjoint (Q i) (Q j)) ∧ (⋃ i, Q i = W.carrier) ∧
      ∀ i, ∀ x y : W.carrier, x.val ∈ Q i → y.val ∈ Q i → W.form x = W.form y ∧
        (fun j => signedLabel O hO.out (W.label x j)) =
          fun j => signedLabel O hO.out (W.label y j) := by
  have values : (Set.range fun x : {x // ∃ γ, (x, γ) ∈ formLabelSet W} =>
      signedLabel O hO.out ∘ x.val).Finite := by
    refine ((rvObject_isResidue_iff _ _ _ W.toRVObject).mp hW).subset ?_
    rintro _ ⟨⟨x, γ, hx, _⟩, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨n, Q, hQ, hdisj, hcover, hconst⟩ := fixed_base_fiber_partition O hO.out P S T
    separate witness (formLabelSet W) (isRVSet_formLabelSet W) values
  refine ⟨n, Q, hQ, hdisj, ?_, fun i x y hx hy => ?_⟩
  · rw [hcover]
    ext x
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨Fin.cons (W.form ⟨x, h⟩)
      (fun j => signedLabel O hO.out (W.label ⟨x, h⟩ j)), h, rfl⟩⟩
  · have hmem : (x.val, Fin.cons (W.form x) (fun j => signedLabel O hO.out (W.label x j))) ∈
        formLabelSet W := ⟨x.property, rfl⟩
    obtain ⟨h, hy'⟩ := (hconst i x.val hx y.val hy _).mp hmem
    have hyy : (⟨y.val, h⟩ : W.carrier) = y := rfl
    rw [hyy] at hy'
    refine ⟨?_, ?_⟩
    · exact congrArg (fun v => v 0) hy'
    · funext j
      exact congrArg (fun v => v j.succ) hy'

end Pieces

/-! ### `[-1]` acts as the identity in positive degree -/

section Final

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include laws sat hres trace cells smooth witness in
/-- `(U, -ω) ≅ (U, ω)` at the level of classes, for an object with an injective label, a constant
volume form and one signed value tuple of the labels. -/
theorem cls_res_negForm_normal {n : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S (n + 1)) (hW : W.IsResidue)
    (hinj : Function.Injective fun x : W.carrier => (W.label x : Fin (n + 1) → RV0 O))
    (hform : ∀ x y, W.form x = W.form y)
    (hclass : ∀ x y, (fun j => signedLabel O hO.out (W.label x j)) =
      fun j => signedLabel O hO.out (W.label y j)) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W.negForm neg, hW⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1)) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W, hW⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1)) := by
  classical
  rcases isEmpty_or_nonempty W.carrier with he | hne
  · have hempty : W.carrier = ∅ := Set.eq_empty_of_isEmpty _
    rw [GradedScissors.cls_eq_zero (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
      (U := ⟨W.negForm neg, hW⟩) hempty,
      GradedScissors.cls_eq_zero (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
      (U := ⟨W, hW⟩) hempty]
  obtain ⟨x0⟩ := hne
  let c := W.form x0
  have hc : ∀ x, W.form x = c := fun x => hform x x0
  have hc' : ∀ x, (W.negForm neg).form x = c * signElement O (-1) := fun x => by
    change W.form x * signElement O (-1) = _
    rw [hc]
  let V := range fun x : W.carrier => (W.label x : Fin (n + 1) → RV0 O)
  have hV : isRVSet (canonicalStructure (L := J) O hO.out P) S V :=
    definable_range_of_rvGraph W.label W.graph
  have hnz : ∀ x ∈ V, ∀ i, x i ≠ 0 := by
    rintro _ ⟨x, rfl⟩ i
    exact label_ne_zero W.toRVObject x i
  obtain ⟨b, ⟨xb, hxb⟩, hb⟩ := witness V hV ⟨_, ⟨x0, rfl⟩⟩
  have hb0 : ∀ i, b i ≠ 0 := hnz b ⟨xb, hxb⟩
  have hVb : ∀ t ∈ V, ∀ i, signedLabel O hO.out (t i) = signedLabel O hO.out (b i) := by
    rintro _ ⟨x, rfl⟩ i
    rw [← hxb]
    exact congrFun (hclass x xb) i
  have hres1 : (MuGammaRVObject.ofSet V hV hnz (fun _ => c)
      (isRVSet_labelImage_form W c hc)).IsResidue := by
    refine (rvObject_isResidue_iff _ _ _ _).mpr
      ((Set.finite_singleton (fun i => signedLabel O hO.out (b i))).subset ?_)
    rintro _ ⟨y, rfl⟩
    exact funext fun i => hVb y.val y.property i
  let Y1 := MuGammaRVObject.ofSet V hV hnz (fun _ => c) (isRVSet_labelImage_form W c hc)
  let Y2 := MuGammaRVObject.ofSet V hV hnz (fun _ => c * signElement O (-1))
    (isRVSet_labelImage_form (W.negForm neg) _ hc')
  have hres2 : Y2.IsResidue := hres1
  have iso1 : W.Isomorphic Y1 := isomorphic_ofSet_labelImage laws sat W hinj c hc
  have iso2 : (W.negForm neg).Isomorphic Y2 := isomorphic_ofSet_labelImage laws sat
    (W.negForm neg) hinj (c * signElement O (-1)) hc'
  have iso3 : Y1.Isomorphic Y2 := ofSet_isomorphic_negForm laws sat hres trace cells smooth hV hnz
    b hb hb0 hVb c (isRVSet_labelImage_form W c hc) (isRVSet_labelImage_form (W.negForm neg) _ hc')
  have e1 := GradedScissors.cls_eq_of_iso
    (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    (U := ⟨W, hW⟩) (V := ⟨Y1, hres1⟩) iso1
  have e2 := GradedScissors.cls_eq_of_iso
    (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    (U := ⟨W.negForm neg, hW⟩) (V := ⟨Y2, hres2⟩) iso2
  have e3 := GradedScissors.cls_eq_of_iso
    (C := muGammaRES (canonicalStructure (L := J) O hO.out P) S)
    (U := ⟨Y1, hres1⟩) (V := ⟨Y2, hres2⟩) iso3
  rw [e1, e2, ← e3]

include laws sat hres trace cells smooth separate witness in
/-- `[(U, -ω)] = [(U, ω)]` in `K₊ μΓRES[k]`, `k > 0`. -/
theorem cls_res_negForm {n : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S (n + 1)) (hW : W.IsResidue) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W.negForm neg, hW⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1)) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W, hW⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1)) := by
  classical
  obtain ⟨m, Q, hQ, hdisj, hcover, hconst⟩ := exists_formLabel_partition T separate witness W hW
  rw [cls_res_partition laws sat m (W.negForm neg) hW Q hQ hdisj hcover,
    cls_res_partition laws sat m W hW Q hQ hdisj hcover]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQU : Q i ⊆ W.carrier := hcover ▸ subset_iUnion Q i
  let R := W.restrict (Q i) (hQ i) hQU
  have hR : R.IsResidue := MuGammaRVObject.restrict_isResidue hW (Q i) (hQ i) hQU
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin R.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := J) O hO.out P S (n := R.arity)
  obtain ⟨N, hdisjT, hcoverT⟩ := R.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  have hT (t : Fin N) : isRVSet (canonicalStructure (L := J) O hO.out P) S
      (R.tagPiece lt t.val) := R.tagPiece_definable lt hlt t.val
  change (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      (⟨(R.negForm neg), hR⟩ :
        (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1)) =
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      (⟨R, hR⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1))
  rw [cls_res_partition laws sat N (R.negForm neg) hR (fun t => R.tagPiece lt t.val) hT
      hdisjT hcoverT,
    cls_res_partition laws sat N R hR (fun t => R.tagPiece lt t.val) hT hdisjT hcoverT]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hTU : R.tagPiece lt t.val ⊆ R.carrier := by
    rw [← hcoverT]
    exact subset_iUnion (fun t : Fin N => R.tagPiece lt t.val) t
  let X := R.restrict (R.tagPiece lt t.val) (hT t) hTU
  have hX : X.IsResidue := MuGammaRVObject.restrict_isResidue hR _ (hT t) hTU
  have hinj : Function.Injective fun x : X.carrier => (X.label x : Fin (n + 1) → RV0 O) :=
    R.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
      (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) t.val
  exact cls_res_negForm_normal laws sat neg hres trace cells smooth witness X hX hinj
    (fun x y => (hconst i ⟨x.val, hQU (hTU x.property)⟩ ⟨y.val, hQU (hTU y.property)⟩
      (hTU x.property) (hTU y.property)).1)
    (fun x y => (hconst i ⟨x.val, hQU (hTU x.property)⟩ ⟨y.val, hQU (hTU y.property)⟩
      (hTU x.property) (hTU y.property)).2)

include laws sat hres trace cells smooth separate witness in
/-- **`[-1]` acts as the identity on `K₊ μΓRES[k]`, `k > 0`** (the paper, before Notation 3.15). -/
theorem cls_res_minusOne_mul_eq {n : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S (n + 1)) (hW : W.IsResidue) :
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj 0) *
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W, hW⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1)) =
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
        (⟨W, hW⟩ : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj (n + 1)) := by
  rw [cls_res_minusOne_mul neg laws sat W hW,
    cls_res_negForm laws sat neg hres trace cells smooth T separate witness W hW]

/-- The inclusion `K₊ μΓRES[*] → K₊ μΓRV[*]` on classes. -/
theorem resInclusion_cls {k : ℕ}
    (U : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) :
    GradedScissors.fullInclusion (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
      (fun U => MuGammaRVObject.IsResidue U)
      ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls U) =
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls U.1 :=
  GradedScissors.semiringMap_cls ((muGammaRV (canonicalStructure (L := J) O hO.out P) S).full
    fun U => MuGammaRVObject.IsResidue U) (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
    (fun U => U.1) id id id id id U

include laws sat hres trace cells smooth separate witness in
/-- The same in `K₊ μΓRV[*]`, for objects of `μΓRES[k]`, `k > 0`. -/
theorem cls_minusOne_mul_residue {n : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S (n + 1)) (hW : W.IsResidue) :
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls (minusOnePoint neg) *
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls W =
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls W := by
  have h := congrArg (GradedScissors.fullInclusion
    (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
    fun U => MuGammaRVObject.IsResidue U)
    (cls_res_minusOne_mul_eq laws sat neg hres trace cells smooth T separate witness W hW)
  rw [map_mul, resInclusion_cls, resInclusion_cls] at h
  exact h

end Final

end IntegrationTCVF.Section3
