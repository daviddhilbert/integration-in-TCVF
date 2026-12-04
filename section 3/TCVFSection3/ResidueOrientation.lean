module

public import TCVFSection3.CellConnected
public import TCVFSection3.ResidueCommutative
public import TCVFSection3.MonomialPieces
import all Section3.RegularOrientation
import all Section4.ResidueEulerMeasure

/-!
# A definable bijection of residue sets preserves the class in `K₊ μΓRES[r]`, `r > 0`

Let `U, V ⊆ (K^+)^r` be definable residue sets, with the identity label and the volume form `1`,
and `q : U → V` a definable bijection. Cut `U` into cells on which `q`, read in residue
coordinates, is continuous (`exists_continuous_cells`). On an open cell, Peterzil–Starchenko's
orientation theorem (`HasPeterzilStarchenkoOrientation`, a literature input of the first paper)
gives a definable exceptional set with empty interior off which `q` has partial derivatives with
a determinant of constant sign `ε`; so `q` is an isomorphism of `μΓRES[r]` from the cell with the
volume form `1` onto its image with the volume form `ε`. On a cell with empty interior the
condition on the Jacobian is void. Since `[−1]` acts trivially on `K₊ μΓRES[r]` for `r > 0`
(`cls_res_negForm_pos`), the signs disappear: `[(U, 1)] = [(V, 1)]` (`cls_res_eq_of_bijection`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5
open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Positive residues -/

theorem residueRV_rvResidue_of_pos {x : RV0 O} (hx : x ∈ positiveResidues) :
    residueRV O (rvResidue O x) = x := by
  obtain ⟨r, -, rfl⟩ := hx
  rw [rvResidue_residueRV]

theorem rvResidue_pos_of_pos {x : RV0 O} (hx : x ∈ positiveResidues) : 0 < rvResidue O x := by
  obtain ⟨r, hr, rfl⟩ := hx
  rwa [rvResidue_residueRV]

theorem residueRV_mem_positiveResidues {r : Residue O} (hr : 0 < r) :
    residueRV O r ∈ positiveResidues := ⟨r, hr, rfl⟩

/-! ### Classes of residue sets -/

section Classes

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

theorem ne_zero_of_posSet {n : ℕ} {A : Set (Fin n → RV0 O)}
    (hpos : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues) : ∀ x ∈ A, ∀ i, x i ≠ 0 :=
  fun x hx i => ne_zero_of_positiveResidue (hpos x hx i)

/-- An object with the identity label on a set of positive residues is a residue object. -/
theorem ofSet_isResidue_of_pos {n : ℕ} {A : Set (Fin n → RV0 O)} (hA : isRVSet M₀ S A)
    (hpos : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues) (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) :
    (MuGammaRVObject.ofSet A hA (ne_zero_of_posSet hpos) ω hω).IsResidue := by
  refine (rvObject_isResidue_iff _ _ _ _).mpr
    ((Set.finite_singleton (fun _ => (1 : SignedValueGroup O))).subset ?_)
  rintro _ ⟨x, rfl⟩
  exact funext fun j => signedLabel_of_positiveResidue (hpos _ x.property j)

/-- The residue object `(A, ω)` on a set of positive residues. -/
@[expose]
def posResObj {n : ℕ} (A : Set (Fin n → RV0 O)) (hA : isRVSet M₀ S A)
    (hpos : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues) (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) : (muGammaRES M₀ S).Obj n :=
  ⟨MuGammaRVObject.ofSet A hA (ne_zero_of_posSet hpos) ω hω, ofSet_isResidue_of_pos hA hpos ω hω⟩

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

include laws sat in
/-- A finite definable partition of a residue set cuts its class in `K₊ μΓRES[*]`. -/
theorem cls_res_posResObj_iUnion {n : ℕ} : ∀ (m : ℕ) {A : Set (Fin n → RV0 O)}
    (hA : isRVSet M₀ S A) (hpos : ∀ x ∈ A, ∀ i, x i ∈ positiveResidues)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ A ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (B : Fin m → Set (Fin n → RV0 O)) (hB : ∀ i, isRVSet M₀ S (B i))
    (hsub : ∀ i, B i ⊆ A) (_hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (_hcover : ⋃ i, B i = A),
    (muGammaRES M₀ S).cls (posResObj A hA hpos ω hω) =
      ∑ i, (muGammaRES M₀ S).cls (posResObj (B i) (hB i) (fun x hx => hpos x (hsub i hx)) ω
        (isRVSet_form_sub hω (hB i) (hsub i))) :=
  fun m A hA hpos ω hω B hB _ hdisj hcover => cls_res_partition laws sat m
    (posResObj A hA hpos ω hω).1 (posResObj A hA hpos ω hω).2 B hB hdisj hcover

end Classes

/-! ### The isomorphism given by a residue map -/

theorem det_normalized_eq {n : ℕ} (y Ry : Fin n → Residue O) (D : Matrix (Fin n) (Fin n) (Residue O)) :
    (Matrix.of fun i j => y j / Ry i * D i j).det = (∏ i, (Ry i)⁻¹) * D.det * ∏ i, y i := by
  have hM : (Matrix.of fun i j => y j / Ry i * D i j) =
      Matrix.diagonal (fun i => (Ry i)⁻¹) * D * Matrix.diagonal y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

theorem sign_det_normalized {n : ℕ} {y Ry : Fin n → Residue O} (hy : ∀ j, 0 < y j)
    (hRy : ∀ i, 0 < Ry i) (D : Matrix (Fin n) (Fin n) (Residue O)) :
    (0 < (Matrix.of fun i j => y j / Ry i * D i j).det ↔ 0 < D.det) ∧
      ((Matrix.of fun i j => y j / Ry i * D i j).det ≠ 0 ↔ D.det ≠ 0) := by
  rw [det_normalized_eq]
  have h1 : 0 < ∏ i, (Ry i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hRy i)
  have h2 : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
  constructor
  · constructor
    · intro h
      by_contra hn
      push Not at hn
      have : (∏ i, (Ry i)⁻¹) * D.det * ∏ i, y i ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le hn) h2.le
      linarith
    · intro h
      exact mul_pos (mul_pos h1 h) h2
  · constructor
    · intro h hD
      exact h (by rw [hD, mul_zero, zero_mul])
    · intro h
      exact mul_ne_zero (mul_ne_zero h1.ne' h) h2.ne'

section Orientation

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (hres : ResidueFieldQE O J)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

include laws sat hres in
/-- **A residue map with partial derivatives of a fixed sign off a thin definable set is an
isomorphism of `μΓRES[r]`** from its domain with the volume form `1` onto its image with the
volume form `±1`. -/
theorem posResObj_cls_eq_of_map {r : ℕ} {C : Set (Fin r → Residue O)}
    (hC : (residueRV O ⁻¹' S.carrier .rv).Definable J C) (hCpos : ∀ y ∈ C, ∀ i, 0 < y i)
    (R : (Fin r → Residue O) → Fin r → Residue O)
    (hRgraph : (residueRV O ⁻¹' S.carrier .rv).Definable J
      {w : Fin r ⊕ Fin r → Residue O | w ∘ Sum.inl ∈ C ∧ w ∘ Sum.inr = R (w ∘ Sum.inl)})
    (hRinj : InjOn R C) (hRpos : ∀ y ∈ C, ∀ i, 0 < R y i)
    {Ex : Set (Fin r → Residue O)} (hEx : (residueRV O ⁻¹' S.carrier .rv).Definable J Ex)
    (hExint : interior Ex = ∅) (s₀ : ℤˣ)
    (hpart : ∀ y ∈ C, y ∉ Ex → ∃ D : Matrix (Fin r) (Fin r) (Residue O),
      (∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt (fun t => R (Function.update y j t) i)
        (D i j) (y j)) ∧ D.det ≠ 0 ∧ signTypeUnitToInt (if 0 < D.det then 1 else -1) = s₀)
    (hU : isRVSet M₀ S (embeddedResidueSet O C)) (hV : isRVSet M₀ S (embeddedResidueSet O (R '' C)))
    (hUpos : ∀ x ∈ embeddedResidueSet O C, ∀ i, x i ∈ positiveResidues)
    (hVpos : ∀ x ∈ embeddedResidueSet O (R '' C), ∀ i, x i ∈ positiveResidues)
    (hωV : isRVSet M₀ S {w : Fin r ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ embeddedResidueSet O (R '' C) ∧
      signedValue O hO.out (w (.inr 0)) = (fun _ => signElement O s₀) (w ∘ Sum.inl)}) :
    (muGammaRES M₀ S).cls (posResObj _ hU hUpos (fun _ => 1) (isRVSet_unitForm hU)) =
      (muGammaRES M₀ S).cls (posResObj _ hV hVpos (fun _ => signElement O s₀) hωV) := by
  classical
  apply GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
  change (MuGammaRVObject.ofSet _ hU (ne_zero_of_posSet hUpos) (fun _ => 1)
    (isRVSet_unitForm hU)).Isomorphic
    (MuGammaRVObject.ofSet _ hV (ne_zero_of_posSet hVpos) (fun _ => signElement O s₀) hωV)
  have hmemU (x : Fin r → RV0 O) (hx : x ∈ embeddedResidueSet O C) :
      rvResidue O ∘ x ∈ C ∧ residueRV O ∘ (rvResidue O ∘ x) = x := by
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have : rvResidue O ∘ (residueRV O ∘ y) = y := funext fun i => rvResidue_residueRV O (y i)
    rw [this]
    exact ⟨hy, rfl⟩
  have hmapV (y : Fin r → Residue O) (hy : y ∈ C) :
      residueRV O ∘ R y ∈ embeddedResidueSet O (R '' C) := by
    rw [embeddedResidueSet_eq_image]
    exact ⟨R y, mem_image_of_mem R hy, rfl⟩
  let f : embeddedResidueSet O C → embeddedResidueSet O (R '' C) := fun x =>
    ⟨residueRV O ∘ R (rvResidue O ∘ x.val), hmapV _ (hmemU x.val x.property).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x x' hxx'
      have h1 : residueRV O ∘ R (rvResidue O ∘ x.val) = residueRV O ∘ R (rvResidue O ∘ x'.val) :=
        congrArg Subtype.val hxx'
      have h2 : R (rvResidue O ∘ x.val) = R (rvResidue O ∘ x'.val) :=
        funext fun i => residueRV_injective O (congrFun h1 i)
      have h3 := hRinj (hmemU x.val x.property).1 (hmemU x'.val x'.property).1 h2
      apply Subtype.ext
      rw [← (hmemU x.val x.property).2, ← (hmemU x'.val x'.property).2, h3]
    · rintro ⟨z, hz⟩
      rw [embeddedResidueSet_eq_image] at hz
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
      have hx : residueRV O ∘ y ∈ embeddedResidueSet O C := by
        rw [embeddedResidueSet_eq_image]
        exact ⟨y, hy, rfl⟩
      refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
      change residueRV O ∘ R (rvResidue O ∘ (residueRV O ∘ y)) = residueRV O ∘ R y
      rw [show rvResidue O ∘ (residueRV O ∘ y) = y from
        funext fun i => rvResidue_residueRV O (y i)]
  let Fe := Equiv.ofBijective f hf
  let one : Fin r → RV0 O := fun _ => 1
  have hone0 : ∀ i, one i ≠ 0 := fun _ => rv_one_ne_zero
  have hcoord (x : Fin r → RV0 O) : residueCoord O one x = rvResidue O ∘ x := by
    funext i
    simp only [residueCoord, one, Function.comp_apply]
    rw [div_one (G := RV0 O)]
  have hscale (z : Fin r → Residue O) : baseScale O one z = residueRV O ∘ z := by
    funext i
    simp only [baseScale, one, Function.comp_apply]
    exact one_mul (M := RV0 O) _
  let φ : (Fin r → RV0 O) → Fin r → RV0 O := fun t => baseScale O one (R (residueCoord O one t))
  have hlabel (x : embeddedResidueSet O C) : (Fe x).val = φ x.val := by
    change residueRV O ∘ R (rvResidue O ∘ x.val) = baseScale O one (R (residueCoord O one x.val))
    rw [hcoord, hscale]
  have hF : SortedDefinableOver (canonicalStructure (L := J) O hO.out P) S.carrier
      (rvGraph (X := CanonicalSort O) fun x : embeddedResidueSet O C => (Fe x).val) := by
    have h := isRVSet_embedded_base hres hRgraph
    unfold isRVSet at h
    convert h using 1
    ext a
    simp only [rvGraph, mem_ofPred_eq, embeddedResidueSet_eq_image, mem_image]
    constructor
    · rintro ⟨x, hx, hFx⟩
      refine ⟨Sum.elim (rvResidue O ∘ x.val) (R (rvResidue O ∘ x.val)),
        ⟨(hmemU x.val x.property).1, rfl⟩, ?_⟩
      funext l
      cases l with
      | inl i =>
        simp only [Function.comp_apply, Sum.elim_inl]
        rw [show a .rv (Sum.inl i) = x.val i from (congrFun hx i).symm]
        exact congrFun (hmemU x.val x.property).2 i
      | inr j =>
        simp only [Function.comp_apply, Sum.elim_inr]
        exact congrFun hFx j
    · rintro ⟨u, ⟨hu1, hu2⟩, hu⟩
      have hx : a .rv ∘ Sum.inl ∈ embeddedResidueSet O C := by
        rw [embeddedResidueSet_eq_image]
        refine ⟨u ∘ Sum.inl, hu1, ?_⟩
        funext i
        exact congrFun hu (Sum.inl i)
      refine ⟨⟨_, hx⟩, rfl, ?_⟩
      change residueRV O ∘ R (rvResidue O ∘ (a .rv ∘ Sum.inl)) = a .rv ∘ Sum.inr
      have hres' : rvResidue O ∘ (a .rv ∘ Sum.inl) = u ∘ Sum.inl := by
        funext i
        show rvResidue O (a .rv (Sum.inl i)) = u (Sum.inl i)
        rw [← (congrFun hu (Sum.inl i) : residueRV O (u (Sum.inl i)) = a .rv (Sum.inl i))]
        exact rvResidue_residueRV O _
      rw [hres', ← hu2]
      funext j
      exact congrFun hu (Sum.inr j)
  -- the exceptional set
  let Bx : Set (Fin r → RV0 O) := embeddedResidueSet O (Ex ∩ C)
  have hBx : isRVSet M₀ S Bx := isRVSet_embedded_base hres (hEx.inter hC)
  have hBxk : RVDimLT O Bx r := by
    refine rvDimLT_of_interior_eq_empty (interior_embeddedResidueSet_eq_empty ?_
      fun y hy i => (hCpos y hy.2 i).ne')
    exact eq_empty_of_subset_empty (hExint ▸ interior_mono inter_subset_left)
  let good (x : embeddedResidueSet O C) : Prop := ∃ D : Matrix (Fin r) (Fin r) (Residue O),
    (∀ i j, IntegrationTCVF.Section2.HasOrderDerivAt
      (fun t => R (Function.update (rvResidue O ∘ x.val) j t) i) (D i j)
      ((rvResidue O ∘ x.val) j)) ∧ D.det ≠ 0 ∧
      signTypeUnitToInt (if 0 < D.det then 1 else -1) = s₀
  let Dm : embeddedResidueSet O C → Matrix (Fin r) (Fin r) (Residue O) := fun x =>
    if h : good x then Matrix.of fun i j => residueCoord O one x.val j /
      R (residueCoord O one x.val) i * h.choose i j else 1
  have hgood (x : embeddedResidueSet O C) (hx : x.val ∉ Bx) : good x := by
    refine hpart _ (hmemU x.val x.property).1 fun hE => hx ?_
    have : x.val ∈ (fun y => residueRV O ∘ y) '' (Ex ∩ C) :=
      ⟨_, ⟨hE, (hmemU x.val x.property).1⟩, (hmemU x.val x.property).2⟩
    rwa [← embeddedResidueSet_eq_image] at this
  have hxpos (x : embeddedResidueSet O C) (j : Fin r) : 0 < residueCoord O one x.val j := by
    rw [hcoord]
    exact hCpos _ (hmemU x.val x.property).1 j
  have hRxpos (x : embeddedResidueSet O C) (i : Fin r) : 0 < R (residueCoord O one x.val) i := by
    rw [hcoord]
    exact hRpos _ (hmemU x.val x.property).1 i
  refine MuGammaRVObject.isomorphic_of_graph_off laws sat _ _ Fe hF φ (fun x => hlabel x) Bx hBx
    hBxk Dm (fun _ => s₀) (fun x _ hx => ?_) (fun x _ hx => ?_) (fun x => ?_)
  · have h := hgood x hx
    change HasNormalizedPartials O φ x.val (Dm x)
    simp only [Dm, h, ↓reduceDIte]
    refine hasNormalizedPartials_baseScale hone0 R (ne_zero_of_posSet hUpos x.val x.property)
      (fun i => by
        rw [signedLabel_of_positiveResidue (hUpos x.val x.property i),
          show one i = 1 from rfl, signedLabel_one])
      (fun i => (hRxpos x i).ne') _ ?_
    rw [hcoord]
    exact h.choose_spec.1
  · have h := hgood x hx
    have hsign := sign_det_normalized (hxpos x) (hRxpos x) h.choose
    have hDm : Dm x = Matrix.of fun i j => residueCoord O one x.val j /
        R (residueCoord O one x.val) i * h.choose i j := by
      simp only [Dm, h, ↓reduceDIte]
    rw [hDm, signedValue_residueRV_of_ne_zero (hsign.2.mpr h.choose_spec.2.1)]
    have key : (if 0 < (Matrix.of fun i j => residueCoord O one x.val j /
        R (residueCoord O one x.val) i * h.choose i j).det then (1 : SignTypeˣ) else -1) =
        (if 0 < h.choose.det then 1 else -1) := by
      by_cases h0 : 0 < h.choose.det
      · simp only [h0, hsign.1.mpr h0, ↓reduceIte]
      · have h0' : ¬ 0 < (Matrix.of fun i j => residueCoord O one x.val j /
            R (residueCoord O one x.val) i * h.choose i j).det := fun h' => h0 (hsign.1.mp h')
        simp only [h0, h0', ↓reduceIte]
    rw [key, h.choose_spec.2.2]
  · have key : ∀ z : embeddedResidueSet O C, valueJacobian O
        (fun i => signedLabel O hO.out (z.val i))
        (fun i => signedLabel O hO.out ((Fe z).val i)) = 1 := by
      intro z
      unfold valueJacobian
      rw [Finset.prod_eq_one fun i _ => signedLabel_of_positiveResidue (hUpos z.val z.property i),
        Finset.prod_eq_one fun i _ => signedLabel_of_positiveResidue (hVpos _ (Fe z).property i),
        inv_one, mul_one]
    have h1 : (1 : SignedValueGroup O) = signElement O s₀ * 1 * signElement O s₀ := by
      rw [mul_one, signElement_mul_self]
    exact h1.trans (congrArg (fun v => signElement O s₀ * v * signElement O s₀) (key x).symm)


omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- A map that is the identity off a definable set and has a definable graph on it is a definable
map. -/
theorem definableMap_of_graph {L' : Language} {k : Type*} [L'.Structure k] {A : Set k} {n : ℕ}
    {X : Set (Fin n → k)} (hX : A.Definable L' X) (g : (Fin n → k) → Fin n → k)
    (hgraph : A.Definable L' {w : Fin n ⊕ Fin n → k | w ∘ Sum.inl ∈ X ∧
      w ∘ Sum.inr = g (w ∘ Sum.inl)})
    (hid : ∀ y ∉ X, g y = y) : A.DefinableMap L' g := by
  classical
  intro j
  unfold Set.DefinableFun
  -- on `X`: a projection of the graph
  let G1 : Set ((Option (Fin n) ⊕ Fin n) → k) :=
    {v | (Sum.elim (v ∘ Sum.inl ∘ some) (v ∘ Sum.inr) : Fin n ⊕ Fin n → k) ∈
      {w : Fin n ⊕ Fin n → k | w ∘ Sum.inl ∈ X ∧ w ∘ Sum.inr = g (w ∘ Sum.inl)} ∧
      v (Sum.inr j) = v (Sum.inl none)}
  have hG1 : A.Definable L' G1 := by
    refine Set.Definable.inter ?_ ?_
    · exact hgraph.preimage_comp (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)
    · exact (Set.DefinableFun.proj L').ofPred_eq (Set.DefinableFun.proj L')
  have hE1 := Set.Definable.exists_of_finite hG1
  -- off `X`: the identity
  have hE2 : A.Definable L' {w : Option (Fin n) → k | w ∘ some ∉ X ∧ w none = w (some j)} :=
    (hX.preimage_comp some).compl.inter
      ((Set.DefinableFun.proj L').ofPred_eq (Set.DefinableFun.proj L'))
  convert hE1.union hE2 using 1
  ext w
  change g (w ∘ some) j = w none ↔ _
  constructor
  · intro hw
    by_cases hx : w ∘ some ∈ X
    · left
      refine ⟨g (w ∘ some), ⟨hx, rfl⟩, ?_⟩
      change g (w ∘ some) j = w none
      exact hw
    · right
      refine ⟨hx, ?_⟩
      rw [hid _ hx] at hw
      exact hw.symm
  · rintro (⟨z, ⟨hx, hz⟩, hzj⟩ | ⟨hx, hw⟩)
    · have hz' : z = g (w ∘ some) := hz
      have hzj' : z j = w none := hzj
      rw [← hz', hzj']
    · rw [hid _ hx]
      exact hw.symm

variable (neg : rv O (-1) ∈ S.carrier .rv)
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
  (omin : IsOMinimal (K := Residue O) J)
  (orient : HasPeterzilStarchenkoOrientation (k := Residue O) J)

include laws sat neg hres trace cells smooth separate witness omin orient in
/-- **A definable bijection of sets of positive residues of positive dimension preserves the class
in `K₊ μΓRES[r]`.** -/
theorem cls_res_eq_of_bijection {r : ℕ} (hr : 0 < r) {U V : Set (Fin r → RV0 O)}
    (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUpos : ∀ x ∈ U, ∀ i, x i ∈ positiveResidues) (hVpos : ∀ x ∈ V, ∀ i, x i ∈ positiveResidues)
    (q : U ≃ V)
    (hq : isRVSet M₀ S {w : Fin r ⊕ Fin r → RV0 O |
      ∃ x : U, x.val = w ∘ Sum.inl ∧ (q x).val = w ∘ Sum.inr}) :
    (muGammaRES M₀ S).cls (posResObj U hU hUpos (fun _ => 1) (isRVSet_unitForm hU)) =
      (muGammaRES M₀ S).cls (posResObj V hV hVpos (fun _ => 1) (isRVSet_unitForm hV)) := by
  classical
  obtain ⟨Tth, hTth, F, qe, only, terms⟩ := id hres
  set Pset : Set (Residue O) := residueRV O ⁻¹' S.carrier .rv with hPset
  -- residue coordinates
  let X : Set (Fin r → Residue O) := residueTrace O U
  have hXdef : Pset.Definable J X := trace U hU
  have hXpos (y : Fin r → Residue O) (hy : y ∈ X) (i : Fin r) : 0 < y i := by
    have := rvResidue_pos_of_pos (hUpos _ hy i)
    rwa [Function.comp_apply, rvResidue_residueRV] at this
  have hemb (x : Fin r → RV0 O) (hx : x ∈ U) : residueRV O ∘ (rvResidue O ∘ x) = x :=
    funext fun i => residueRV_rvResidue_of_pos (hUpos x hx i)
  have hembV (x : Fin r → RV0 O) (hx : x ∈ V) : residueRV O ∘ (rvResidue O ∘ x) = x :=
    funext fun i => residueRV_rvResidue_of_pos (hVpos x hx i)
  let qbar : (Fin r → Residue O) → Fin r → Residue O := fun y =>
    if h : residueRV O ∘ y ∈ U then rvResidue O ∘ (q ⟨_, h⟩).val else y
  have hqbar (y : Fin r → Residue O) (hy : y ∈ X) :
      qbar y = rvResidue O ∘ (q ⟨residueRV O ∘ y, hy⟩).val := by
    simp only [qbar, show residueRV O ∘ y ∈ U from hy, ↓reduceDIte]
  have hqbar_id (y : Fin r → Residue O) (hy : y ∉ X) : qbar y = y := by
    simp only [qbar, show ¬ residueRV O ∘ y ∈ U from hy, ↓reduceDIte]
  have hqbar_emb (y : Fin r → Residue O) (hy : y ∈ X) :
      residueRV O ∘ qbar y = (q ⟨residueRV O ∘ y, hy⟩).val := by
    rw [hqbar y hy]
    exact hembV _ (q _).property
  have hqbar_pos (y : Fin r → Residue O) (hy : y ∈ X) (i : Fin r) : 0 < qbar y i := by
    rw [hqbar y hy]
    exact rvResidue_pos_of_pos (hVpos _ (q _).property i)
  have hqbar_inj : InjOn qbar X := by
    intro y hy y' hy' h
    have h1 : residueRV O ∘ qbar y = residueRV O ∘ qbar y' := congrArg (fun z => residueRV O ∘ z) h
    rw [hqbar_emb y hy, hqbar_emb y' hy'] at h1
    have h2 := q.injective (Subtype.ext h1)
    have h3 := congrArg Subtype.val h2
    simp only at h3
    funext i
    exact residueRV_injective O (congrFun h3 i)
  -- the graph of `qbar` on `X`
  have hGraph : Pset.Definable J {w : Fin r ⊕ Fin r → Residue O | w ∘ Sum.inl ∈ X ∧
      w ∘ Sum.inr = qbar (w ∘ Sum.inl)} := by
    have h := trace _ hq
    convert h using 1
    ext w
    simp only [residueTrace, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hw⟩
      refine ⟨⟨_, hx⟩, rfl, ?_⟩
      rw [← hqbar_emb _ hx, ← hw]
      rfl
    · rintro ⟨x, hx, hqx⟩
      have hxU : residueRV O ∘ (w ∘ Sum.inl) ∈ U := by
        rw [show residueRV O ∘ (w ∘ Sum.inl) = x.val from hx.symm]
        exact x.property
      refine ⟨hxU, ?_⟩
      funext i
      have h1 : (q ⟨residueRV O ∘ (w ∘ Sum.inl), hxU⟩).val = residueRV O ∘ (w ∘ Sum.inr) := by
        rw [show (⟨residueRV O ∘ (w ∘ Sum.inl), hxU⟩ : U) = x from Subtype.ext hx.symm]
        exact hqx
      rw [hqbar _ hxU, Function.comp_apply, h1, Function.comp_apply, Function.comp_apply,
        rvResidue_residueRV]
      rfl
  have hGraph' : Pset.Definable J {w : Fin (r + r) → Residue O | prefixPart w ∈ X ∧
      (fun i => w (Fin.natAdd r i)) = qbar (prefixPart w)} := by
    have h := Set.Definable.preimage_comp (finSumFinEquiv : Fin r ⊕ Fin r → Fin (r + r)) hGraph
    convert h using 1
    ext w
    simp only [mem_ofPred_eq, mem_preimage]
    have e1 : (w ∘ (finSumFinEquiv : Fin r ⊕ Fin r → Fin (r + r))) ∘ Sum.inl =
        fun i => w (Fin.castAdd r i) := by
      funext i
      simp
    have e2 : (w ∘ (finSumFinEquiv : Fin r ⊕ Fin r → Fin (r + r))) ∘ Sum.inr =
        fun i => w (Fin.natAdd r i) := by
      funext i
      simp
    rw [e1, e2]
    rfl
  have hqbarDef : Pset.DefinableMap J qbar := definableMap_of_graph hXdef qbar hGraph hqbar_id
  -- cells on which `qbar` is continuous
  obtain ⟨k, C, hCdef, hCcell, hCcont, hCdisj, hCcover⟩ := exists_continuous_cells cells qbar hGraph'
  have hCX (i : Fin k) : C i ⊆ X := hCcover ▸ subset_iUnion C i
  -- the pieces
  have hgraphC (i : Fin k) : Pset.Definable J {w : Fin r ⊕ Fin r → Residue O |
      w ∘ Sum.inl ∈ C i ∧ w ∘ Sum.inr = qbar (w ∘ Sum.inl)} := by
    have h := hGraph.inter ((hCdef i).preimage_comp Sum.inl)
    convert h using 1
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hCX i h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have himgC (i : Fin k) : Pset.Definable J (qbar '' C i) := by
    have h := ((hgraphC i).preimage_comp (Sum.swap : Fin r ⊕ Fin r → Fin r ⊕ Fin r)).exists_of_finite
    convert h using 1
    ext z
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, by simpa [Function.comp_def] using hy, by
        funext i
        simp [Function.comp_def]⟩
    · rintro ⟨y, h1, h2⟩
      refine ⟨y, by simpa [Function.comp_def] using h1, ?_⟩
      have := h2
      simp only [Function.comp_def, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl,
        Sum.elim_inr] at this
      exact this.symm
  have hUi (i : Fin k) : isRVSet M₀ S (embeddedResidueSet O (C i)) :=
    isRVSet_embedded_base hres (hCdef i)
  have hVi (i : Fin k) : isRVSet M₀ S (embeddedResidueSet O (qbar '' C i)) :=
    isRVSet_embedded_base hres (himgC i)
  have hUipos (i : Fin k) : ∀ x ∈ embeddedResidueSet O (C i), ∀ j, x j ∈ positiveResidues := by
    intro x hx j
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact residueRV_mem_positiveResidues (hXpos y (hCX i hy) j)
  have hVipos (i : Fin k) : ∀ x ∈ embeddedResidueSet O (qbar '' C i), ∀ j,
      x j ∈ positiveResidues := by
    intro x hx j
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
    exact residueRV_mem_positiveResidues (hqbar_pos y (hCX i hy) j)
  have hUisub (i : Fin k) : embeddedResidueSet O (C i) ⊆ U := by
    intro x hx
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hCX i hy
  have hVisub (i : Fin k) : embeddedResidueSet O (qbar '' C i) ⊆ V := by
    intro x hx
    rw [embeddedResidueSet_eq_image] at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
    show residueRV O ∘ qbar y ∈ V
    rw [hqbar_emb y (hCX i hy)]
    exact (q _).property
  -- each piece keeps its class
  have hpiece (i : Fin k) :
      (muGammaRES M₀ S).cls (posResObj _ (hUi i) (hUipos i) (fun _ => 1)
        (isRVSet_unitForm (hUi i))) =
      (muGammaRES M₀ S).cls (posResObj _ (hVi i) (hVipos i) (fun _ => 1)
        (isRVSet_unitForm (hVi i))) := by
    -- the exceptional set and the sign
    obtain ⟨Ex, s₀, hExdef, hExint, hpart⟩ : ∃ (Ex : Set (Fin r → Residue O)) (s₀ : ℤˣ),
        Pset.Definable J Ex ∧ interior Ex = ∅ ∧
        ∀ y ∈ C i, y ∉ Ex → ∃ D : Matrix (Fin r) (Fin r) (Residue O),
          (∀ a b, IntegrationTCVF.Section2.HasOrderDerivAt
            (fun t => qbar (Function.update y b t) a) (D a b) (y b)) ∧ D.det ≠ 0 ∧
          signTypeUnitToInt (if 0 < D.det then 1 else -1) = s₀ := by
      have hopen_or : (IsOMinimalCell J r (C i) ∧ IsOpen (C i)) ∨ interior (C i) = ∅ := by
        rcases hCcell i with he | hcell
        · right
          rw [he]
          exact interior_empty
        · rcases IsOMinimalCell.isOpen_or_interior_eq_empty hcell with ho | hint
          · exact Or.inl ⟨hcell, ho⟩
          · exact Or.inr hint
      rcases hopen_or with ⟨hcell, hopen⟩ | hint
      · have hconn := definablyConnectedDomain_of_cell F terms omin hcell
          ((hCdef i).mono (subset_univ _)) hopen
        have hinj : LocallyInjectiveOn qbar (C i) := fun y _ =>
          ⟨univ, isOpen_univ, mem_univ _, fun a ha b hb h =>
            hqbar_inj (hCX i ha.1) (hCX i hb.1) h⟩
        obtain ⟨hEdef, hEint, hsign⟩ := orient Pset (C i) qbar (hCdef i) hqbarDef hopen hconn
          (hCcont i) hinj
        have hreg (y : Fin r → Residue O) (hy : y ∈ C i) (hyE : y ∉ C i \ regularLocus qbar 1) :
            ∃ D : Matrix (Fin r) (Fin r) (Residue O),
              (∀ a b, IntegrationTCVF.Section2.HasOrderDerivAt
                (fun t => qbar (Function.update y b t) a) (D a b) (y b)) ∧ D.det ≠ 0 ∧
              D = orderJacobian qbar y := by
          have hyreg : y ∈ regularLocus qbar 1 := by
            by_contra h
            exact hyE ⟨hy, h⟩
          obtain ⟨W, hW, hyW, J', hrank⟩ := hyreg
          refine ⟨orderJacobian qbar y, fun a b => ?_, ?_, rfl⟩
          · rw [orderJacobian_eq_jet J' hyW]
            have h := J'.derivative [] (by simp) y hyW b a
            rw [J'.base] at h
            exact IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr h
          · rw [orderJacobian_eq_jet J' hyW]
            have := (square_rank_iff_det_ne_zero (J'.jacobian y)).mp (by rw [hrank]; simp)
            exact this
        rcases hsign with hpos | hneg
        · refine ⟨C i \ regularLocus qbar 1, 1, hEdef, hEint, fun y hy hyE => ?_⟩
          obtain ⟨D, hD, hD0, rfl⟩ := hreg y hy hyE
          refine ⟨orderJacobian qbar y, hD, hD0, ?_⟩
          have h := hpos y ⟨hy, by by_contra h; exact hyE ⟨hy, h⟩⟩
          simp only [h, ↓reduceIte]
          rfl
        · refine ⟨C i \ regularLocus qbar 1, -1, hEdef, hEint, fun y hy hyE => ?_⟩
          obtain ⟨D, hD, hD0, rfl⟩ := hreg y hy hyE
          refine ⟨orderJacobian qbar y, hD, hD0, ?_⟩
          have h := hneg y ⟨hy, by by_contra h; exact hyE ⟨hy, h⟩⟩
          simp only [not_lt.mpr h.le, ↓reduceIte]
          exact signTypeUnitToInt_neg_one
      · exact ⟨C i, 1, hCdef i, hint, fun y hy hyE => absurd hy hyE⟩
    -- the form graph of the constant sign
    have hωV : isRVSet M₀ S {w : Fin r ⊕ Fin 1 → RV0 O |
        w ∘ Sum.inl ∈ embeddedResidueSet O (qbar '' C i) ∧
        signedValue O hO.out (w (.inr 0)) = (fun _ => signElement O s₀) (w ∘ Sum.inl)} := by
      rcases Int.units_eq_one_or s₀ with rfl | rfl
      · rw [show (fun _ : Fin r → RV0 O => signElement O (1 : ℤˣ)) =
          fun _ => (1 : SignedValueGroup O) from funext fun _ => map_one _]
        exact isRVSet_unitForm (hVi i)
      · have h := isRVSet_constForm (hVi i) neg rv_neg_one_ne_zero
        convert h using 1
        ext w
        simp only [mem_ofPred_eq, signedLabel_rv_neg_one]
    have hiso := posResObj_cls_eq_of_map laws sat hres (hCdef i)
      (fun y hy => hXpos y (hCX i hy)) qbar (hgraphC i) (hqbar_inj.mono (hCX i))
      (fun y hy => hqbar_pos y (hCX i hy)) hExdef hExint s₀ hpart (hUi i) (hVi i) (hUipos i)
      (hVipos i) hωV
    rw [hiso]
    rcases Int.units_eq_one_or s₀ with rfl | rfl
    · rfl
    · -- the sign `-1` is absorbed in positive degree
      have hW := ofSet_isResidue_of_pos (hVi i) (hVipos i) (fun _ => 1) (isRVSet_unitForm (hVi i))
      have hneg := cls_res_negForm_pos laws sat neg hres trace cells smooth T separate witness hr
        _ hW
      refine Eq.trans ?_ hneg
      apply GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
      refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
        (fun _ => rfl) (fun x => ?_)
      rw [Equiv.Perm.sign_one, map_one, mul_one]
      change signElement O (-1) = 1 * signElement O (-1)
      rw [one_mul]
  -- the two partitions
  have hUcover : ⋃ i, embeddedResidueSet O (C i) = U := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      exact hUisub i hx
    · intro hx
      have hy : rvResidue O ∘ x ∈ X := by
        change residueRV O ∘ (rvResidue O ∘ x) ∈ U
        rw [hemb x hx]
        exact hx
      rw [← hCcover] at hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      refine ⟨i, ?_⟩
      rw [embeddedResidueSet_eq_image]
      exact ⟨_, hi, hemb x hx⟩
  have hUdisj : Pairwise fun i j => Disjoint (embeddedResidueSet O (C i))
      (embeddedResidueSet O (C j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    rw [embeddedResidueSet_eq_image] at hxi hxj
    obtain ⟨y, hy, rfl⟩ := hxi
    obtain ⟨y', hy', hyy'⟩ := hxj
    have : y' = y := funext fun l => residueRV_injective O (congrFun hyy' l)
    subst this
    exact Set.disjoint_left.mp (hCdisj hij) hy hy'
  have hVcover : ⋃ i, embeddedResidueSet O (qbar '' C i) = V := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      exact hVisub i hx
    · intro hx
      obtain ⟨u, hu⟩ := q.surjective ⟨x, hx⟩
      have hy : rvResidue O ∘ u.val ∈ X := by
        change residueRV O ∘ (rvResidue O ∘ u.val) ∈ U
        rw [hemb u.val u.property]
        exact u.property
      have hyC := hy
      rw [← hCcover] at hyC
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyC
      refine ⟨i, ?_⟩
      rw [embeddedResidueSet_eq_image]
      refine ⟨qbar (rvResidue O ∘ u.val), mem_image_of_mem qbar hi, ?_⟩
      show residueRV O ∘ qbar (rvResidue O ∘ u.val) = x
      rw [hqbar_emb _ hy]
      have : (⟨residueRV O ∘ (rvResidue O ∘ u.val), hy⟩ : U) = u :=
        Subtype.ext (hemb u.val u.property)
      rw [this, hu]
  have hVdisj : Pairwise fun i j => Disjoint (embeddedResidueSet O (qbar '' C i))
      (embeddedResidueSet O (qbar '' C j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    rw [embeddedResidueSet_eq_image] at hxi hxj
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hxi
    obtain ⟨_, ⟨y', hy', rfl⟩, hyy'⟩ := hxj
    have h1 : qbar y' = qbar y := funext fun l => residueRV_injective O (congrFun hyy' l)
    have := hqbar_inj (hCX j hy') (hCX i hy) h1
    subst this
    exact Set.disjoint_left.mp (hCdisj hij) hy hy'
  rw [cls_res_posResObj_iUnion laws sat k hU hUpos (fun _ => 1) (isRVSet_unitForm hU) _ hUi hUisub
      hUdisj hUcover,
    cls_res_posResObj_iUnion laws sat k hV hVpos (fun _ => 1) (isRVSet_unitForm hV) _ hVi hVisub
      hVdisj hVcover]
  exact Finset.sum_congr rfl fun i _ => hpiece i


include laws sat neg hres trace cells smooth separate witness omin orient in
/-- `cls_res_eq_of_bijection` for sets given in two degrees that are equal. -/
theorem cls_res_eq_of_bijection_cast {r r' : ℕ} (hrr : r = r') (hr : 0 < r)
    {U : Set (Fin r → RV0 O)} {V : Set (Fin r' → RV0 O)} (hU : isRVSet M₀ S U)
    (hV : isRVSet M₀ S V) (hUpos : ∀ x ∈ U, ∀ i, x i ∈ positiveResidues)
    (hVpos : ∀ x ∈ V, ∀ i, x i ∈ positiveResidues) (q : U ≃ V)
    (hq : isRVSet M₀ S {w : Fin r ⊕ Fin r' → RV0 O |
      ∃ x : U, x.val = w ∘ Sum.inl ∧ (q x).val = w ∘ Sum.inr}) :
    (muGammaRES M₀ S).cls (posResObj U hU hUpos (fun _ => 1) (isRVSet_unitForm hU)) =
      (muGammaRES M₀ S).cls (posResObj V hV hVpos (fun _ => 1) (isRVSet_unitForm hV)) := by
  subst hrr
  exact cls_res_eq_of_bijection laws sat hres neg trace cells smooth T separate witness omin orient
    hr hU hV hUpos hVpos q hq

end Orientation

end IntegrationTCVF.Section3
