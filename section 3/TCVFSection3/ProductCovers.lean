module

public import TCVFSection3.CoverWeights
public import Section4.RectangleProducts
import all Section4.NormalRectangles
import all Section4.ResidueProducts
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices
import all Section4.RectangleClasses
import all Section4.CanonicalChartMaps
import all Section4.ValueScissors
import all Section4.SignedRectangleFactors

/-!
# Products of covers

The product of two weighted rectangles `R`, `R'` (`WRect.prod`) has the residue coordinates of
`R` and of `R'` first, then their value coordinates; so its coordinates are those of `R × R'`
regrouped (`regroup`), and the volume form is the product of the two volume forms multiplied by
the sign of the regrouping (`prodPerm`). Charts of `R` and `R'` in objects `U` and `V` give a chart
of the product rectangle in `U × V` (`WChart.prod`), and covers of `U` and `V` give a cover of
`U × V` (`WCover.prod`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The coordinates `(u, u', z, z')` regrouped as `((u, z), (u', z'))`. -/
@[expose]
def regroup (m m' r r' : ℕ) : Fin (m + m') ⊕ Fin (r + r') ≃ (Fin m ⊕ Fin r) ⊕ (Fin m' ⊕ Fin r') :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)

@[simp] theorem regroup_inl_castAdd (m m' r r' : ℕ) (a : Fin m) :
    regroup m m' r r' (.inl (Fin.castAdd m' a)) = .inl (.inl a) := by
  simp [regroup]

@[simp] theorem regroup_inl_natAdd (m m' r r' : ℕ) (a : Fin m') :
    regroup m m' r r' (.inl (Fin.natAdd m a)) = .inr (.inl a) := by
  simp [regroup]

@[simp] theorem regroup_inr_castAdd (m m' r r' : ℕ) (b : Fin r) :
    regroup m m' r r' (.inr (Fin.castAdd r' b)) = .inl (.inr b) := by
  simp [regroup]

@[simp] theorem regroup_inr_natAdd (m m' r r' : ℕ) (b : Fin r') :
    regroup m m' r r' (.inr (Fin.natAdd r b)) = .inr (.inr b) := by
  simp [regroup]

@[simp] theorem regroup_symm_inl_inl (m m' r r' : ℕ) (a : Fin m) :
    (regroup m m' r r').symm (.inl (.inl a)) = .inl (Fin.castAdd m' a) := by
  simp [regroup]

@[simp] theorem regroup_symm_inl_inr (m m' r r' : ℕ) (b : Fin r) :
    (regroup m m' r r').symm (.inl (.inr b)) = .inr (Fin.castAdd r' b) := by
  simp [regroup]

@[simp] theorem regroup_symm_inr_inl (m m' r r' : ℕ) (a : Fin m') :
    (regroup m m' r r').symm (.inr (.inl a)) = .inl (Fin.natAdd m a) := by
  simp [regroup]

@[simp] theorem regroup_symm_inr_inr (m m' r r' : ℕ) (b : Fin r') :
    (regroup m m' r r').symm (.inr (.inr b)) = .inr (Fin.natAdd r b) := by
  simp [regroup]

section ProdRect

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  {k l : ℕ}

local instance prAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance prSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
  (R' : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) l)

omit [LinearOrder F] in
theorem prod_degree : (R.rect.m + R'.rect.m) + (R.rect.r + R'.rect.r) = k + l := by
  have h1 := R.rect.degree
  have h2 := R'.rect.degree
  omega

/-- The canonical coordinates of the product rectangle. -/
@[expose]
def prodCanon : Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r) ≃ Fin (k + l) :=
  finSumFinEquiv.trans (finCongr (prod_degree R R'))

/-- The coordinates of the product rectangle read in the coordinates of `R` and `R'`. -/
@[expose]
def prodCol : Fin (k + l) ≃ Fin k ⊕ Fin l :=
  (prodCanon R R').symm.trans ((regroup _ _ _ _).trans (Equiv.sumCongr R.canon R'.canon))

/-- The permutation regrouping the coordinates of the product rectangle. -/
@[expose]
def prodPerm : Equiv.Perm (Fin (k + l)) :=
  (prodCol R R').trans finSumFinEquiv

omit [LinearOrder F] in
/-- **Without residue coordinates in the second factor, no regrouping is needed.** -/
theorem prodPerm_eq_one (hm : R'.rect.m = 0) : prodPerm R R' = 1 := by
  have key : ∀ y, prodPerm R R' (prodCanon R R' y) = prodCanon R R' y := by
    rintro (a | y)
    · refine Fin.addCases (fun a => ?_) (fun a' => ?_) a
      · apply Fin.ext
        simp [prodPerm, prodCol, prodCanon, WRect.canon]
      · exact Fin.elim0 (Fin.cast hm a')
    · refine Fin.addCases (fun b => ?_) (fun b' => ?_) y
      · apply Fin.ext
        simp [prodPerm, prodCol, prodCanon, WRect.canon, hm]
      · apply Fin.ext
        simp [prodPerm, prodCol, prodCanon, WRect.canon]
        have h1 := R.rect.degree
        omega
  ext j
  obtain ⟨y, rfl⟩ := (prodCanon R R').surjective j
  rw [key]
  rfl

omit [LinearOrder F] [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The positive signed values of a cartesian product. -/
theorem signedSet_cartesian {r r' : ℕ} (D : Set (Fin r → Additive O.ValueGroupˣ))
    (D' : Set (Fin r' → Additive O.ValueGroupˣ)) :
    signedSet (cartesian D D') = {w | w ∘ finSumFinEquiv ∘ Sum.inl ∈ signedSet D ∧
      w ∘ finSumFinEquiv ∘ Sum.inr ∈ signedSet D'} := by
  ext w
  constructor
  · rintro ⟨γ, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
  · rintro ⟨⟨γ₁, h₁, e₁⟩, ⟨γ₂, h₂, e₂⟩⟩
    refine ⟨Sum.elim γ₁ γ₂ ∘ finSumFinEquiv.symm, ⟨?_, ?_⟩, ?_⟩
    · convert h₁ using 1
      funext i
      simp
    · convert h₂ using 1
      funext i
      simp
    · funext i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      rcases j with j | j
      · simpa using congrFun e₁ j
      · simpa using congrFun e₂ j

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include interpret hmul in
/-- **The product of two weighted rectangles.** -/
@[expose]
def WRect.prod : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) (k + l) where
  rect := ⟨R.rect.m + R'.rect.m, R.rect.r + R'.rect.r, prod_degree R R',
    packedProduct O v (Equiv.refl _) (Equiv.refl _) R.rect.units R'.rect.units,
    cartesian R.rect.values R'.rect.values, by
      rw [packedProduct_code]
      exact (isRVSet_precomp _ R.rect.unitsDef).inter (isRVSet_precomp _ R'.rect.unitsDef),
    cartesian_definable R.rect.valuesDef R'.rect.valuesDef⟩
  form β := signElement O (Equiv.Perm.sign (prodPerm R R')) *
    (R.form (β ∘ finSumFinEquiv ∘ Sum.inl) * R'.form (β ∘ finSumFinEquiv ∘ Sum.inr))
  form_def := by
    have h := ((R.valueObj interpret).prod hmul (R'.valueObj interpret)).form_definable
      ⟨0, by show 0 < 1 * 1; omega⟩
    have h2 := form_def_const_mul hmul h (gdef_signElement hmul (Equiv.Perm.sign (prodPerm R R')))
    convert h2 using 1
    ext w
    constructor
    · rintro ⟨x, hx, hw⟩
      have hx' : x.val ∈ {w | w ∘ finSumFinEquiv ∘ Sum.inl ∈ signedSet R.rect.values ∧
          w ∘ finSumFinEquiv ∘ Sum.inr ∈ signedSet R'.rect.values} :=
        (signedSet_cartesian R.rect.values R'.rect.values) ▸ x.property
      exact ⟨⟨x.val, hx'⟩, hx, hw⟩
    · rintro ⟨x, hx, hw⟩
      have hx' : x.val ∈ signedSet (cartesian R.rect.values R'.rect.values) := by
        rw [signedSet_cartesian]
        exact x.property
      exact ⟨⟨x.val, hx'⟩, hx, hw⟩

omit [LinearOrder F] in
/-- The canonical coordinates of the product rectangle. -/
theorem WRect.prod_canon : (R.prod R' interpret hmul).canon = prodCanon R R' := rfl

/-- The point of `R` of a point of the product rectangle. -/
abbrev prodLeft (p : Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r) → RV0 O) :
    Fin R.rect.m ⊕ Fin R.rect.r → RV0 O :=
  p ∘ (regroup _ _ _ _).symm ∘ Sum.inl

/-- The point of `R'` of a point of the product rectangle. -/
abbrev prodRight (p : Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r) → RV0 O) :
    Fin R'.rect.m ⊕ Fin R'.rect.r → RV0 O :=
  p ∘ (regroup _ _ _ _).symm ∘ Sum.inr

omit [LinearOrder F] in
/-- **The points of the product rectangle.** -/
theorem WRect.mem_prod_points (p : Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r) → RV0 O) :
    p ∈ (R.prod R' interpret hmul).rect.points ↔
      prodLeft R R' p ∈ R.rect.points ∧ prodRight R R' p ∈ R'.rect.points := by
  change p ∘ Sum.inl ∈ unitSet O v (Equiv.refl _) (packedProduct O v (Equiv.refl _) (Equiv.refl _)
    R.rect.units R'.rect.units) ∧ p ∘ Sum.inr ∈ positiveSharp O v
      (cartesian R.rect.values R'.rect.values) ↔ _
  rw [packedProduct_code, positiveSharp_product]
  have e1 : (prodLeft R R' p) ∘ Sum.inl = p ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inl := by
    funext a
    simp
  have e2 : (prodLeft R R' p) ∘ Sum.inr = p ∘ Sum.inr ∘ finSumFinEquiv ∘ Sum.inl := by
    funext a
    simp
  have e3 : (prodRight R R' p) ∘ Sum.inl = p ∘ Sum.inl ∘ finSumFinEquiv ∘ Sum.inr := by
    funext a
    simp
  have e4 : (prodRight R R' p) ∘ Sum.inr = p ∘ Sum.inr ∘ finSumFinEquiv ∘ Sum.inr := by
    funext a
    simp
  change (_ ∧ _) ∧ (_ ∧ _) ↔ ((prodLeft R R' p) ∘ Sum.inl ∈ _ ∧ (prodLeft R R' p) ∘ Sum.inr ∈ _) ∧
    ((prodRight R R' p) ∘ Sum.inl ∈ _ ∧ (prodRight R R' p) ∘ Sum.inr ∈ _)
  rw [e1, e2, e3, e4]
  tauto

end ProdRect

/-! ### The product chart -/

section ProdChart

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  {k l : ℕ}

local instance pcAdditiveStructure' : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance pcSignedStructure' : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

variable (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
  (R' : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) l)
  (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

omit [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem zsgn_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    zsgn (((Equiv.Perm.sign σ : ℤ) : F)) = Equiv.Perm.sign σ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [zsgn]

/-- The matrix of exponents of the product chart. -/
@[expose]
def prodMatrix (M : Matrix (Fin k) (Fin k) F) (M' : Matrix (Fin l) (Fin l) F) :
    Matrix (Fin (k + l)) (Fin (k + l)) F :=
  (Matrix.fromBlocks M 0 0 M').submatrix finSumFinEquiv.symm (prodCol R R')

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem prodMatrix_det (M : Matrix (Fin k) (Fin k) F) (M' : Matrix (Fin l) (Fin l) F) :
    (prodMatrix R R' M M').det = ((Equiv.Perm.sign (prodPerm R R') : ℤ) : F) * (M.det * M'.det) := by
  have e : prodMatrix R R' M M' = ((Matrix.fromBlocks M 0 0 M').submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm).submatrix id (prodPerm R R') := by
    ext i j
    simp [prodMatrix, prodPerm]
  rw [e, Matrix.det_permute', Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

theorem prodMatrix_detSign {M : Matrix (Fin k) (Fin k) F} {M' : Matrix (Fin l) (Fin l) F}
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) :
    detSign (prodMatrix R R' M M') = Equiv.Perm.sign (prodPerm R R') * (detSign M * detSign M') := by
  rw [detSign_eq_zsgn, detSign_eq_zsgn, detSign_eq_zsgn, prodMatrix_det,
    zsgn_mul (by rcases Int.units_eq_one_or (Equiv.Perm.sign (prodPerm R R')) with h | h <;>
      rw [h] <;> simp) (mul_ne_zero hM hM'), zsgn_mul hM hM', zsgn_sign]

omit [IsStrictOrderedRing F] [LinearOrder F] in
/-- The column of the product chart of a coordinate of the first rectangle. -/
theorem prodCol_symm_inl (b : Fin k) :
    (prodCol R R').symm (.inl b) = prodCanon R R' ((regroup _ _ _ _).symm (.inl (R.canon.symm b))) := by
  simp [prodCol]

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem prodCol_symm_inr (b : Fin l) :
    (prodCol R R').symm (.inr b) = prodCanon R R' ((regroup _ _ _ _).symm (.inr (R'.canon.symm b))) := by
  simp [prodCol]

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem prodCanon_symm_prodCol_symm_inl
    (t : Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r) → RV0 O) (b : Fin k) :
    t ((prodCanon R R').symm ((prodCol R R').symm (.inl b))) = prodLeft R R' t (R.canon.symm b) := by
  rw [prodCol_symm_inl, Equiv.symm_apply_apply]
  rfl

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem prodCanon_symm_prodCol_symm_inr
    (t : Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r) → RV0 O) (b : Fin l) :
    t ((prodCanon R R').symm ((prodCol R R').symm (.inr b))) = prodRight R R' t (R'.canon.symm b) := by
  rw [prodCol_symm_inr, Equiv.symm_apply_apply]
  rfl

omit [IsStrictOrderedRing F] [LinearOrder F] in
/-- A product over the coordinates of a point of the product rectangle, split. -/
theorem prod_prodCanon {M : Type*} [CommMonoid M] (φ : RV0 O → M)
    (t : Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r) → RV0 O) :
    ∏ j, φ (t ((prodCanon R R').symm j)) =
      (∏ b, φ (prodLeft R R' t (R.canon.symm b))) * ∏ b, φ (prodRight R R' t (R'.canon.symm b)) := by
  rw [Fintype.prod_equiv (prodCol R R') (fun j => φ (t ((prodCanon R R').symm j)))
    (fun y => φ (t ((prodCanon R R').symm ((prodCol R R').symm y)))) (fun j => by simp),
    Fintype.prod_sum_type]
  simp only [prodCanon_symm_prodCol_symm_inl, prodCanon_symm_prodCol_symm_inr]

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
theorem prod_label_inl {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l}
    (x : (U.prod V).carrier) (a : Fin k) :
    ((U.prod V).label x : Fin (k + l) → RV0 O) (finSumFinEquiv (.inl a)) =
      (U.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ : Fin k → RV0 O) a := by
  simp only [MuGammaRVObject.prod, GeneralizedEuler.Section5.RVObject.cartesianProduct,
    GeneralizedEuler.Section5.RVObject.productLabel,
    Function.comp_apply, Equiv.symm_apply_apply]
  rfl

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
theorem prod_label_inr {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l}
    (x : (U.prod V).carrier) (a : Fin l) :
    ((U.prod V).label x : Fin (k + l) → RV0 O) (finSumFinEquiv (.inr a)) =
      (V.label ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ : Fin l → RV0 O) a := by
  simp only [MuGammaRVObject.prod, GeneralizedEuler.Section5.RVObject.cartesianProduct,
    GeneralizedEuler.Section5.RVObject.productLabel,
    Function.comp_apply, Equiv.symm_apply_apply]
  rfl

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
theorem prod_form {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l}
    (x : (U.prod V).carrier) :
    (U.prod V).form x = U.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
      V.form ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := rfl

/-- **The product chart**: charts of `R` in `U` and of `R'` in `V` give a chart of the product
rectangle in `U × V`. -/
@[expose]
def WChart.prod {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l} (g : WChart R U)
    (g' : WChart R' V) : WChart (R.prod R' interpret hmul) (U.prod V) where
  toFun p := ⟨Sum.elim (g.toFun ⟨prodLeft R R' p.val,
      ((R.mem_prod_points R' interpret hmul p.val).mp p.property).1⟩).val
    (g'.toFun ⟨prodRight R R' p.val,
      ((R.mem_prod_points R' interpret hmul p.val).mp p.property).2⟩).val ∘ finSumFinEquiv.symm,
    by
      constructor
      · change (Sum.elim _ _ ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘ Sum.inl ∈ U.carrier
        convert (g.toFun ⟨prodLeft R R' p.val,
          ((R.mem_prod_points R' interpret hmul p.val).mp p.property).1⟩).property using 1
        funext i
        simp
      · change (Sum.elim _ _ ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘ Sum.inr ∈ V.carrier
        convert (g'.toFun ⟨prodRight R R' p.val,
          ((R.mem_prod_points R' interpret hmul p.val).mp p.property).2⟩).property using 1
        funext i
        simp⟩
  injective p q h := by
    have h1 := congrArg (fun x : (U.prod V).carrier => x.val ∘ finSumFinEquiv ∘ Sum.inl) h
    have h2 := congrArg (fun x : (U.prod V).carrier => x.val ∘ finSumFinEquiv ∘ Sum.inr) h
    simp only [Function.comp_def, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at h1 h2
    have e1 := g.injective (Subtype.ext (funext fun i => congrFun h1 i))
    have e2 := g'.injective (Subtype.ext (funext fun i => congrFun h2 i))
    have e1' := congrArg Subtype.val e1
    have e2' := congrArg Subtype.val e2
    apply Subtype.ext
    funext y
    obtain ⟨z, rfl⟩ := (regroup _ _ _ _).symm.surjective y
    rcases z with z | z
    · exact congrFun e1' z
    · exact congrFun e2' z
  graph := by
    let f₁ : (Fin R.rect.m ⊕ Fin R.rect.r) ⊕ Fin U.arity →
        (Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r)) ⊕ Fin (U.arity + V.arity) :=
      Sum.map ((regroup _ _ _ _).symm ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
    let f₂ : (Fin R'.rect.m ⊕ Fin R'.rect.r) ⊕ Fin V.arity →
        (Fin (R.rect.m + R'.rect.m) ⊕ Fin (R.rect.r + R'.rect.r)) ⊕ Fin (U.arity + V.arity) :=
      Sum.map ((regroup _ _ _ _).symm ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) f₁ g.graph)
      (isRVSet_precomp (M := M₀) (S := S) f₂ g'.graph)
    refine (congrArg (isRVSet M₀ S) (Set.ext fun w => ?_)).mpr h
    constructor
    · rintro ⟨p, hp, hq⟩
      refine ⟨⟨⟨prodLeft R R' p.val, ((R.mem_prod_points R' interpret hmul p.val).mp
          p.property).1⟩, ?_, ?_⟩, ⟨⟨prodRight R R' p.val, ((R.mem_prod_points R' interpret hmul
          p.val).mp p.property).2⟩, ?_, ?_⟩⟩
      · change prodLeft R R' p.val = (w ∘ f₁) ∘ Sum.inl
        rw [hp]
        rfl
      · change _ = (w ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl
        rw [← hq]
        funext i
        simp
      · change prodRight R R' p.val = (w ∘ f₂) ∘ Sum.inl
        rw [hp]
        rfl
      · change _ = (w ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr
        rw [← hq]
        funext i
        simp
    · rintro ⟨⟨q₁, hq₁, hg₁⟩, ⟨q₂, hq₂, hg₂⟩⟩
      have hl : prodLeft R R' (w ∘ Sum.inl) = q₁.val := hq₁.symm
      have hr : prodRight R R' (w ∘ Sum.inl) = q₂.val := hq₂.symm
      have hmem : w ∘ Sum.inl ∈ (R.prod R' interpret hmul).rect.points :=
        (R.mem_prod_points R' interpret hmul _).mpr ⟨hl ▸ q₁.property, hr ▸ q₂.property⟩
      refine ⟨⟨w ∘ Sum.inl, hmem⟩, rfl, ?_⟩
      have e₁ : (⟨prodLeft R R' (w ∘ Sum.inl), ((R.mem_prod_points R' interpret hmul _).mp
          hmem).1⟩ : R.rect.points) = q₁ := Subtype.ext hl
      have e₂ : (⟨prodRight R R' (w ∘ Sum.inl), ((R.mem_prod_points R' interpret hmul _).mp
          hmem).2⟩ : R'.rect.points) = q₂ := Subtype.ext hr
      change Sum.elim (g.toFun ⟨_, _⟩).val (g'.toFun ⟨_, _⟩).val ∘ finSumFinEquiv.symm = _
      rw [e₁, e₂]
      have hg₁' : (g.toFun q₁).val = w ∘ Sum.inr ∘ finSumFinEquiv ∘ Sum.inl := hg₁
      have hg₂' : (g'.toFun q₂).val = w ∘ Sum.inr ∘ finSumFinEquiv ∘ Sum.inr := hg₂
      rw [hg₁', hg₂']
      funext i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      rcases j with j | j <;> simp
  c i := Sum.elim g.c g'.c (finSumFinEquiv.symm i)
  c_ne i := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j | j
    · simpa using g.c_ne j
    · simpa using g'.c_ne j
  M := prodMatrix R R' g.M g'.M
  det_ne := by
    rw [prodMatrix_det]
    refine mul_ne_zero ?_ (mul_ne_zero g.det_ne g'.det_ne)
    rcases Int.units_eq_one_or (Equiv.Perm.sign (prodPerm R R')) with h | h <;> rw [h] <;> simp
  label p := by
    have hq := (R.mem_prod_points R' interpret hmul p.val).mp p.property
    have eL : ∀ h, (⟨(Sum.elim (g.toFun ⟨prodLeft R R' p.val, hq.1⟩).val
        (g'.toFun ⟨prodRight R R' p.val, hq.2⟩).val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘
          Sum.inl, h⟩ : U.carrier) = g.toFun ⟨prodLeft R R' p.val, hq.1⟩ :=
      fun h => Subtype.ext (funext fun i => by simp)
    have eR : ∀ h, (⟨(Sum.elim (g.toFun ⟨prodLeft R R' p.val, hq.1⟩).val
        (g'.toFun ⟨prodRight R R' p.val, hq.2⟩).val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘
          Sum.inr, h⟩ : V.carrier) = g'.toFun ⟨prodRight R R' p.val, hq.2⟩ :=
      fun h => Subtype.ext (funext fun i => by simp)
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rw [scaledMonomial_one]
    simp only [Function.comp_apply]
    rw [Fintype.prod_equiv (prodCol R R')
      (fun j' => P (prodMatrix R R' g.M g'.M (finSumFinEquiv j) j')
        (p.val ((R.prod R' interpret hmul).canon.symm j')))
      (fun y => P (Matrix.fromBlocks g.M 0 0 g'.M j y)
        (p.val ((prodCanon R R').symm ((prodCol R R').symm y)))) (fun j' => by
          simp [prodMatrix, WRect.prod_canon]; rfl), Fintype.prod_sum_type]
    simp only [prodCanon_symm_prodCol_symm_inl, prodCanon_symm_prodCol_symm_inr]
    rcases j with a | a
    · rw [prod_label_inl]
      erw [eL _]
      rw [g.label, scaledMonomial_one]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        Equiv.symm_apply_apply, Sum.elim_inl]
      have h0 : ∏ x, P 0 (p.val ((regroup R.rect.m R'.rect.m R.rect.r R'.rect.r).symm
          (Sum.inr (R'.canon.symm x)))) = 1 :=
        Finset.prod_eq_one fun x _ => power_zero_of_pos P powers (R'.point_pos hq.2 _)
      simp only [Function.comp_apply, h0]
      congr 1
      exact (mul_one (M := RV0 O) _).symm
    · rw [prod_label_inr]
      erw [eR _]
      rw [g'.label, scaledMonomial_one]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Equiv.symm_apply_apply, Sum.elim_inr]
      have h0 : ∏ x, P 0 (p.val ((regroup R.rect.m R'.rect.m R.rect.r R'.rect.r).symm
          (Sum.inl (R.canon.symm x)))) = 1 :=
        Finset.prod_eq_one fun x _ => power_zero_of_pos P powers (R.point_pos hq.1 _)
      simp only [Function.comp_apply, h0]
      congr 1
      exact (one_mul (M := RV0 O) _).symm
  form p := by
    have hq := (R.mem_prod_points R' interpret hmul p.val).mp p.property
    have eL : ∀ h, (⟨(Sum.elim (g.toFun ⟨prodLeft R R' p.val, hq.1⟩).val
        (g'.toFun ⟨prodRight R R' p.val, hq.2⟩).val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘
          Sum.inl, h⟩ : U.carrier) = g.toFun ⟨prodLeft R R' p.val, hq.1⟩ :=
      fun h => Subtype.ext (funext fun i => by simp)
    have eR : ∀ h, (⟨(Sum.elim (g.toFun ⟨prodLeft R R' p.val, hq.1⟩).val
        (g'.toFun ⟨prodRight R R' p.val, hq.2⟩).val ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘
          Sum.inr, h⟩ : V.carrier) = g'.toFun ⟨prodRight R R' p.val, hq.2⟩ :=
      fun h => Subtype.ext (funext fun i => by simp)
    have hL := g.form ⟨prodLeft R R' p.val, hq.1⟩
    have hR := g'.form ⟨prodRight R R' p.val, hq.2⟩
    have hlhs : (R.prod R' interpret hmul).formAt p.val =
        signElement O (Equiv.Perm.sign (prodPerm R R')) *
          (R.formAt (prodLeft R R' p.val) * R'.formAt (prodRight R R' p.val)) := by
      simp only [WRect.formAt, WRect.prod]
      congr 3
    have hP : ∏ i, lab (p.val ((R.prod R' interpret hmul).canon.symm i)) =
        (∏ b, lab (prodLeft R R' p.val (R.canon.symm b))) *
          ∏ b, lab (prodRight R R' p.val (R'.canon.symm b)) :=
      prod_prodCanon R R' (fun x => lab x) p.val
    have hQ : ∀ h, ∏ i, lab (((U.prod V).label ⟨Sum.elim (g.toFun ⟨prodLeft R R' p.val, hq.1⟩).val
        (g'.toFun ⟨prodRight R R' p.val, hq.2⟩).val ∘ finSumFinEquiv.symm, h⟩ :
          Fin (k + l) → RV0 O) i) =
        (∏ a, lab ((U.label (g.toFun ⟨prodLeft R R' p.val, hq.1⟩) : Fin k → RV0 O) a)) *
          ∏ a, lab ((V.label (g'.toFun ⟨prodRight R R' p.val, hq.2⟩) : Fin l → RV0 O) a) := by
      intro h
      rw [Fintype.prod_equiv finSumFinEquiv.symm _ (fun y => lab (((U.prod V).label
        ⟨Sum.elim (g.toFun ⟨prodLeft R R' p.val, hq.1⟩).val
          (g'.toFun ⟨prodRight R R' p.val, hq.2⟩).val ∘ finSumFinEquiv.symm, h⟩ :
            Fin (k + l) → RV0 O) (finSumFinEquiv y))) (fun i => by simp), Fintype.prod_sum_type]
      simp only [prod_label_inl, prod_label_inr]
      erw [eL _, eR _]
    unfold valueJacobian at hL hR ⊢
    erw [hlhs, prod_form, eL _, eR _, hP, hQ _, prodMatrix_detSign R R' g.det_ne g'.det_ne, map_mul,
      map_mul, hL, hR, mul_inv]
    ac_rfl

include interpret hmul powers in
theorem WChart.prod_image {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l}
    (g : WChart R U) (g' : WChart R' V) :
    (WChart.prod R R' interpret hmul powers g g').image =
      {x | x ∘ finSumFinEquiv ∘ Sum.inl ∈ g.image ∧ x ∘ finSumFinEquiv ∘ Sum.inr ∈ g'.image} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨⟨⟨prodLeft R R' p.val, ((R.mem_prod_points R' interpret hmul p.val).mp p.property).1⟩,
      ?_⟩, ⟨⟨prodRight R R' p.val, ((R.mem_prod_points R' interpret hmul p.val).mp p.property).2⟩,
      ?_⟩⟩
    · change _ = (Sum.elim _ _ ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘ Sum.inl
      funext i
      simp
    · change _ = (Sum.elim _ _ ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∘ Sum.inr
      funext i
      simp
  · rintro ⟨⟨q₁, h₁⟩, ⟨q₂, h₂⟩⟩
    let p₀ := Sum.elim q₁.val q₂.val ∘ regroup _ _ _ _
    have hl : prodLeft R R' p₀ = q₁.val := funext fun i => by simp [p₀]
    have hr : prodRight R R' p₀ = q₂.val := funext fun i => by simp [p₀]
    have hmem : p₀ ∈ (R.prod R' interpret hmul).rect.points :=
      (R.mem_prod_points R' interpret hmul p₀).mpr ⟨hl ▸ q₁.property, hr ▸ q₂.property⟩
    refine ⟨⟨p₀, hmem⟩, ?_⟩
    have e₁ : (⟨prodLeft R R' p₀, ((R.mem_prod_points R' interpret hmul p₀).mp hmem).1⟩ :
        R.rect.points) = q₁ := Subtype.ext hl
    have e₂ : (⟨prodRight R R' p₀, ((R.mem_prod_points R' interpret hmul p₀).mp hmem).2⟩ :
        R'.rect.points) = q₂ := Subtype.ext hr
    change Sum.elim (g.toFun ⟨_, _⟩).val (g'.toFun ⟨_, _⟩).val ∘ finSumFinEquiv.symm = x
    have h₁' : (g.toFun q₁).val = x ∘ finSumFinEquiv ∘ Sum.inl := h₁
    have h₂' : (g'.toFun q₂).val = x ∘ finSumFinEquiv ∘ Sum.inr := h₂
    rw [e₁, e₂, h₁', h₂']
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    rcases j with j | j <;> simp

include interpret hmul powers in
/-- **The product of two covers** of the carriers of two objects is a cover of the carrier of
their product. -/
@[expose]
def WCover.prod {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l}
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) U U.carrier)
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) V V.carrier) :
    WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) (U.prod V) (U.prod V).carrier :=
  (WCover.ofFamily (fun a : Fin C.n × Fin D.n => (C.rect a.1).prod (D.rect a.2) interpret hmul)
    (fun a => WChart.prod (C.rect a.1) (D.rect a.2) interpret hmul powers (C.chart a.1)
      (D.chart a.2)) (by
      rintro ⟨i, j⟩ ⟨i', j'⟩ ne
      rw [WChart.prod_image, WChart.prod_image]
      apply Set.disjoint_left.mpr
      rintro x ⟨h1, h2⟩ ⟨h1', h2'⟩
      by_cases hi : i = i'
      · subst hi
        have hj : j ≠ j' := fun e => ne (by rw [e])
        exact Set.disjoint_left.mp (D.disjoint hj) h2 h2'
      · exact Set.disjoint_left.mp (C.disjoint hi) h1 h1')).congrSet (by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨i, j⟩, h⟩
      rw [WChart.prod_image] at h
      exact ⟨C.chart_image_subset i h.1, D.chart_image_subset j h.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp ((Set.ext_iff.mp C.cover _).mpr h1)
      obtain ⟨j, hj⟩ := mem_iUnion.mp ((Set.ext_iff.mp D.cover _).mpr h2)
      refine ⟨⟨i, j⟩, ?_⟩
      rw [WChart.prod_image]
      exact ⟨hi, hj⟩)

end ProdChart

/-! ### The weight of a product -/

section ProdWeight

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance pwAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance pwSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S) (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
  (trace : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
      (residueRV O ⁻¹' S.carrier .rv).Definable J (residueTrace O D))
  (cells : HasCellDecomposition J (residueRV O ⁻¹' S.carrier .rv))
  (smooth : HasOMinimalGenericSmoothness J (Residue O))
  (Tsec : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => Tsec.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (omin : IsOMinimal (K := Residue O) J)
  (constRank : HasConstantRankFibers J (Residue O))
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)
  (balNeg : res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
      ⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩) =
    val ((muGamma (J := JS) A F).cls (minusOnePointGamma hmul)))
  (avoid : RealizesAffineAvoidance G
    (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
  (lang : ValueLanguage (J := JG) G)
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (g : F → PositiveField K →* PositiveField K) (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (base : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).1 ∈ G)
  (qe : ∀ {N : Type} [Finite N] (φ : SortedFormula J F (FullRVVariables S N)),
    ∃ q : SortedFormula J F (FullRVVariables S N), q.IsQF ∧ ∀ x,
      q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (pd : PowerDerivatives O P)
  {JH : Language} [JH.Structure (Residue O)] (B : Set (Residue O))
  (prim : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (baseRes : ∀ t : S.carrier .rv, ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (rep : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)
  (balPt : ∀ l, res ((muGammaRES (canonicalStructure (L := J) O hO.out P) S).cls
    (unitsObj hv hs l)) = val ((muGamma (J := JS) A F).cls (onesObj hmul l)))
  (reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) →
    A.Definable JS D)
  (decomp : ∀ {n : ℕ} (V : Set (Fin n → RV0 O)) (ω : (Fin n → RV0 O) → SignedValueGroup O),
    isRVSet (canonicalStructure (L := J) O hO.out P) S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)} →
    (∀ x ∈ V, ∀ i, x i ≠ 0) → HasFiberedDecompositionWith S (formGraph V ω) (MonomialOn S))
  (hcomm : ∀ a b, res a * val b = val b * res a)



local notation "M₀" => canonicalStructure (L := J) O hO.out P

omit hO [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] [LinearOrder K] [IsStrictOrderedRing K] in
theorem cls_single_congr {h : ℕ} {Z : Set (Fin h → SignedValueGroup O)} (hZ : A.Definable JS Z)
    {σ σ' : Z → SignedValueGroup O} (e : σ = σ')
    (hσ : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = σ x})
    (hσ' : A.Definable JS {w : Fin (h + 1) → SignedValueGroup O |
      ∃ x : Z, x.val = Fin.init w ∧ w (Fin.last h) = σ' x}) :
    (muGamma (J := JS) A F).cls (MuValueObject.single Z hZ σ hσ) =
      (muGamma (J := JS) A F).cls (MuValueObject.single Z hZ σ' hσ') := by
  subst e
  rfl

variable {k l : ℕ} (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
  (R' : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) l)

include interpret hmul in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
theorem prodForm_def : A.Definable JS {w : Fin ((R.rect.r + R'.rect.r) + 1) → SignedValueGroup O |
    ∃ x : signedSet (cartesian R.rect.values R'.rect.values), x.val = Fin.init w ∧
      w (Fin.last _) = R.form (x.val ∘ finSumFinEquiv ∘ Sum.inl) *
        R'.form (x.val ∘ finSumFinEquiv ∘ Sum.inr)} := by
  have h := ((R.valueObj interpret).prod hmul (R'.valueObj interpret)).form_definable
    ⟨0, by show 0 < 1 * 1; omega⟩
  convert h using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    have hx' : x.val ∈ {w | w ∘ finSumFinEquiv ∘ Sum.inl ∈ signedSet R.rect.values ∧
        w ∘ finSumFinEquiv ∘ Sum.inr ∈ signedSet R'.rect.values} :=
      (signedSet_cartesian R.rect.values R'.rect.values) ▸ x.property
    exact ⟨⟨x.val, hx'⟩, hx, hw⟩
  · rintro ⟨x, hx, hw⟩
    have hx' : x.val ∈ signedSet (cartesian R.rect.values R'.rect.values) := by
      rw [signedSet_cartesian]
      exact x.property
    exact ⟨⟨x.val, hx'⟩, hx, hw⟩

include laws sat in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The residue factor of a product rectangle is the product of the residue factors. -/
theorem prod_unitObj_cls :
    (muGammaRES M₀ S).cls ((R.prod R' interpret hmul).unitObj hv hs) =
      (muGammaRES M₀ S).cls (R.unitObj hv hs) * (muGammaRES M₀ S).cls (R'.unitObj hv hs) := by
  refine (GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S) ?_).trans
    (cls_res_prod laws sat _ _ (R.unitObj hv hs).2 (R'.unitObj hv hs).2)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => ?_) 1
    (fun x => ?_) (fun x => ?_)
  · change x ∈ unitSet O v (Equiv.refl _) (packedProduct O v (Equiv.refl _) (Equiv.refl _)
      R.rect.units R'.rect.units) ↔ _
    rw [packedProduct_code]
    exact Iff.rfl
  · exact sumElim_comp_finSumFinEquiv (α := RV0 O) x.val
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    exact (mul_one _).symm

include interpret hmul in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- The value factor with the product volume form is the product of the value factors. -/
theorem prod_valueCls :
    (muGamma (J := JS) A F).cls (MuValueObject.single (signedSet (cartesian R.rect.values
      R'.rect.values)) (signedSet_definable interpret (cartesian_definable R.rect.valuesDef
        R'.rect.valuesDef)) (fun x => R.form (x.val ∘ finSumFinEquiv ∘ Sum.inl) *
          R'.form (x.val ∘ finSumFinEquiv ∘ Sum.inr)) (prodForm_def interpret hmul R R')) =
      (muGamma (J := JS) A F).cls (R.valueObj interpret) *
        (muGamma (J := JS) A F).cls (R'.valueObj interpret) := by
  rw [← cls_prod_gamma F hmul]
  apply GradedScissors.cls_eq_of_iso (C := muGamma (J := JS) A F)
  refine MuValueObject.isomorphic_of_perm F _ _ (finCongr (Nat.mul_one 1).symm) 1
    (fun t x => ?_) (fun t x => ?_)
  · change x ∈ signedSet (cartesian R.rect.values R'.rect.values) ↔
      x ∈ {w | w ∘ finSumFinEquiv ∘ Sum.inl ∈ signedSet R.rect.values ∧
        w ∘ finSumFinEquiv ∘ Sum.inr ∈ signedSet R'.rect.values}
    rw [signedSet_cartesian]
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    rfl

include interpret hmul laws sat neg hres trace cells smooth separate witness balNeg hcomm in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- **The tensor of a product rectangle is the product of the tensors.** The sign of the
regrouping of the coordinates is absorbed by the residue factor, of positive degree whenever the
regrouping is not trivial. -/
theorem WRect.prod_tens :
    (R.prod R' interpret hmul).tens interpret hv hs res val =
      R.tens interpret hv hs res val * R'.tens interpret hv hs res val := by
  unfold WRect.tens
  have hZ := signedSet_definable interpret (cartesian_definable R.rect.valuesDef R'.rect.valuesDef)
  have hτ := prodForm_def interpret hmul R R'
  have key : res ((muGammaRES M₀ S).cls ((R.prod R' interpret hmul).unitObj hv hs)) *
      val ((muGamma (J := JS) A F).cls ((R.prod R' interpret hmul).valueObj interpret)) =
      res ((muGammaRES M₀ S).cls ((R.prod R' interpret hmul).unitObj hv hs)) *
        val ((muGamma (J := JS) A F).cls (MuValueObject.single _ hZ
          (fun x => R.form (x.val ∘ finSumFinEquiv ∘ Sum.inl) *
            R'.form (x.val ∘ finSumFinEquiv ∘ Sum.inr)) hτ)) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (prodPerm R R')) with h1 | h1
    · congr 2
      apply cls_single_congr
      funext x
      change signElement O (Equiv.Perm.sign (prodPerm R R')) * _ = _
      rw [h1, map_one, one_mul]
    · have hm : 0 < (R.prod R' interpret hmul).rect.m := by
        change 0 < R.rect.m + R'.rect.m
        by_contra h0
        have h2 : R'.rect.m = 0 := by omega
        rw [prodPerm_eq_one R R' h2, Equiv.Perm.sign_one] at h1
        exact absurd h1 (by decide)
      rw [← res_mul_val_neg (hmul := hmul) (laws := laws) (sat := sat) (neg := neg) (hres := hres)
        (trace := trace) (cells := cells) (smooth := smooth) (Tsec := Tsec) (separate := separate)
        (witness := witness) (res := res) (val := val) (balNeg := balNeg) hm _ hZ _ hτ]
      congr 2
      apply cls_single_congr
      funext x
      change signElement O (Equiv.Perm.sign (prodPerm R R')) * _ = _
      rw [h1]
  rw [key, prod_unitObj_cls interpret hmul laws sat hv hs R R', prod_valueCls interpret hmul R R',
    map_mul, map_mul]
  calc res ((muGammaRES M₀ S).cls (R.unitObj hv hs)) * res ((muGammaRES M₀ S).cls
        (R'.unitObj hv hs)) * (val ((muGamma (J := JS) A F).cls (R.valueObj interpret)) *
          val ((muGamma (J := JS) A F).cls (R'.valueObj interpret)))
      = res ((muGammaRES M₀ S).cls (R.unitObj hv hs)) * (res ((muGammaRES M₀ S).cls
        (R'.unitObj hv hs)) * val ((muGamma (J := JS) A F).cls (R.valueObj interpret))) *
          val ((muGamma (J := JS) A F).cls (R'.valueObj interpret)) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [hcomm]
        simp only [mul_assoc]

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp hcomm in
/-- **The weight is multiplicative.** -/
theorem coverWeight_prod {U : MuGammaRVObject M₀ S k} {V : MuGammaRVObject M₀ S l}
    {W : MuGammaRVObject M₀ S (k + l)} (h : (muGammaRV M₀ S).IsProduct U V W) :
    coverWeight interpret sat neg res val hv hs powers reflect decomp W =
      coverWeight interpret sat neg res val hv hs powers reflect decomp U *
        coverWeight interpret sat neg res val hv hs powers reflect decomp V := by
  obtain ⟨Φ⟩ := h
  have Φ' : (U.prod V).Hom W := Φ
  let C := Classical.choice (exists_cover (v := v) (G := G) (JG := JG) (A := A) interpret hv powers
    reflect neg sat decomp U U.definable subset_rfl)
  let D := Classical.choice (exists_cover (v := v) (G := G) (JG := JG) (A := A) interpret hv powers
    reflect neg sat decomp V V.definable subset_rfl)
  let DW := Classical.choice (exists_cover (v := v) (G := G) (JG := JG) (A := A) interpret hv powers
    reflect neg sat decomp W W.definable subset_rfl)
  have hP := cover_sums_eq_of_hom interpret affine hmul laws sat neg hres trace cells smooth Tsec
    separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base
    qe pd B prim baseRes rep balPt Φ' (WCover.prod interpret hmul powers C D) DW
  rw [coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate witness
      omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd B
      prim baseRes rep balPt reflect decomp DW, ← hP,
    coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate witness
      omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd B
      prim baseRes rep balPt reflect decomp C,
    coverWeight_eq interpret affine hmul laws sat neg hres trace cells smooth Tsec separate witness
      omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd B
      prim baseRes rep balPt reflect decomp D]
  change ∑ t, ((C.rect ((Fintype.equivFin (Fin C.n × Fin D.n)).symm t).1).prod
    (D.rect ((Fintype.equivFin (Fin C.n × Fin D.n)).symm t).2) interpret hmul).tens interpret hv hs
      res val = _
  rw [Fintype.sum_equiv (Fintype.equivFin (Fin C.n × Fin D.n)).symm _
    (fun a => ((C.rect a.1).prod (D.rect a.2) interpret hmul).tens interpret hv hs res val)
    (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact WRect.prod_tens interpret hmul laws sat neg hres trace cells smooth Tsec separate witness res
    val balNeg hv hs hcomm (C.rect i) (D.rect j)

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp hcomm in
/-- **The left inverse of `μΓD`**: the homomorphism `K₊ μΓRV[*] → T` induced by the weight. -/
@[expose]
def coverLift : (muGammaRV M₀ S).Semiring →+* Tg :=
  (muGammaRV M₀ S).semiringLift
    (fun X => coverWeight interpret sat neg res val hv hs powers reflect decomp X)
    (fun h => coverWeight_iso interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd
      B prim baseRes rep balPt reflect decomp h)
    (fun h => coverWeight_empty interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp h)
    (fun h => coverWeight_unit interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp h)
    (fun h => coverWeight_cut interpret affine hmul laws sat neg hres trace cells smooth Tsec separate
      witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd
      B prim baseRes rep balPt reflect decomp h)
    (fun h => coverWeight_prod interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp hcomm h)

include interpret affine hmul laws sat neg hres trace cells smooth separate witness omin constRank
  balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd prim baseRes rep balPt reflect
  decomp hcomm in
theorem coverLift_cls {n : ℕ} (X : MuGammaRVObject M₀ S n) :
    coverLift interpret affine hmul laws sat neg hres trace cells smooth Tsec separate witness omin
      constRank res val balNeg avoid lang hv hs pull g agrees units clamp powers base qe pd B prim
      baseRes rep balPt reflect decomp hcomm ((muGammaRV M₀ S).cls X) =
      coverWeight interpret sat neg res val hv hs powers reflect decomp X := by
  unfold coverLift
  apply GradedScissors.semiringLift_cls
  · exact fun h => coverWeight_iso interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp h
  · exact fun h => coverWeight_empty interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp h
  · exact fun h => coverWeight_unit interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp h
  · exact fun h => coverWeight_cut interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp h
  · exact fun h => coverWeight_prod interpret affine hmul laws sat neg hres trace cells smooth Tsec
      separate witness omin constRank res val balNeg avoid lang hv hs pull g agrees units clamp
      powers base qe pd B prim baseRes rep balPt reflect decomp hcomm h

end ProdWeight

end IntegrationTCVF.Section3
