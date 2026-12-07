module

public import TCVFSection3.ResidueCovers
import all Section4.ResidueWeights
import all Section4.DefinableResidueMatrices
import all Section4.CanonicalChartMaps
import all Section4.ValuePullback

/-!
# Proposition 3.19 · `μΓD` is an isomorphism

The weight `coverLift` (module `TCVFSection3.ProductCovers`) is instantiated in the tensor product
`T = K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*]`, with `res = [U] ↦ [U] ⊗ 1` and `val = [I] ↦ 1 ⊗ [I]`.
The hypotheses of the weight on the target hold there: the images of the residue and value
semirings commute, and the balance of the tensor product over `K₊ μΓ^c[*]`,
`(c · 1) ⊗ 1 = 1 ⊗ (c · 1)`, exchanges the residue point `[t]` of degree `0` with the value point
`[vrv(t)]` (`tensor_balPoint`; the case `t = rv(−1)` is `tensor_balNeg`) and the residue object of
the positive units of degree `l` with the point `(1, …, 1)` of `Γ^l` (`tensor_balPt`): the image of
a finite value object in `K₊ μΓRES[*]` is the sum of its atoms (`finiteValue_point`,
`finiteValue_ones`), and these atoms are the residue point and the units (`atomOf_point`,
`atomOf_ones`).

The weight undoes the lift of `μΓ` (`coverLift_gammaValue`) and is the identity on `K₊ μΓRES[*]`
(`coverLift_residue`), so it is a left inverse of `μΓD` (`coverLift_leftInverse`). Hence `μΓD` is
injective (`muGammaD_injective`) and, with the surjectivity, bijective
(`muGammaD_bijective`, Proposition 3.19).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject FirstOrder Set
open GeneralizedEuler.Section4.Polyhedral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Atoms of points and of units -/

section Atoms

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JS : Language} [J.Structure K] [J.Structure (Residue O)]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem definable_singleton_elim0 :
    A.Definable JS ({Fin.elim0} : Set (Fin 0 → SignedValueGroup O)) := by
  convert Set.definable_univ (L := JS) (A := A) (α := Fin 0) using 1
  ext x
  simp only [mem_singleton_iff, mem_univ, iff_true]
  exact funext fun i => i.elim0

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem definable_form_elim0 {σ : SignedValueGroup O}
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = σ}) :
    A.Definable JS {w : Fin (0 + 1) → SignedValueGroup O |
      ∃ x : ({Fin.elim0} : Set (Fin 0 → SignedValueGroup O)), x.val = Fin.init w ∧
        w (Fin.last 0) = (fun _ => σ) x} := by
  convert hc using 1
  ext w
  constructor
  · rintro ⟨x, hx, hw⟩
    exact hw
  · intro hw
    exact ⟨⟨Fin.elim0, rfl⟩, funext fun i => i.elim0, hw⟩

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [Field F] in
/-- The image in `K₊ μΓRES[0]` of the value point with the volume form `σ` is the atom at the
empty tuple. -/
theorem finiteValue_point {σ : SignedValueGroup O}
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = σ}) :
    finiteValue (P := P) (S := S) defSharp (MuValueObject.point σ hc) =
      atomOf (P := P) (S := S) defSharp Fin.elim0 σ := by
  let p₀ : (MuValueObject.point (J := JS) σ hc).data.points :=
    ⟨⟨0, Nat.one_pos⟩, ⟨Fin.elim0, mem_univ _⟩⟩
  have hp (p : (MuValueObject.point (J := JS) σ hc).data.points) : p = p₀ :=
    Sigma.subtype_ext (Subsingleton.elim (α := Fin 1) _ _) (funext fun i => i.elim0)
  unfold finiteValue
  rw [finsum_eq_single _ p₀ fun p hne => absurd (hp p) hne]
  rfl

include laws sat in
omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [Field F] in
/-- The atom at the empty tuple with the volume form `vrv(t)` is the residue point `[t]`. -/
theorem atomOf_point {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = lab t}) :
    atomOf (P := P) (S := S) defSharp Fin.elim0 (lab t) =
      (muGammaRES M₀ S).cls (⟨MuGammaRVObject.point t ht ht0,
        MuGammaRVObject.point_isResidue t ht ht0⟩ : (muGammaRES M₀ S).Obj 0) := by
  rw [atomOf_eq defSharp definable_singleton_elim0 _ (definable_form_elim0 hc)]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => ?_) 1
    (fun x => funext fun i => i.elim0) (fun x => ?_)
  · constructor
    · intro _
      exact mem_univ _
    · intro _
      exact ⟨fun j => j.elim0, funext fun i => i.elim0⟩
  · rw [atomObject_form, Equiv.Perm.sign_one, map_one, mul_one]
    rfl

variable [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] [Field F] in
/-- The image in `K₊ μΓRES[l]` of the point `(1, …, 1)` of `Γ^l` with the volume form `1` is the
atom at that point. -/
theorem finiteValue_ones (l : ℕ) :
    finiteValue (P := P) (S := S) defSharp (onesObj hmul l) =
      atomOf (P := P) (S := S) defSharp (fun _ : Fin l => (1 : SignedValueGroup O)) 1 := by
  let p₀ : (onesObj hmul l).data.points := ⟨⟨0, Nat.one_pos⟩, ⟨fun _ => 1, rfl⟩⟩
  have hp (p : (onesObj hmul l).data.points) : p = p₀ :=
    Sigma.subtype_ext (Subsingleton.elim (α := Fin 1) _ _) p.2.property
  unfold finiteValue
  rw [finsum_eq_single _ p₀ fun p hne => absurd (hp p) hne]
  rfl

include laws sat hmul in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The atom at `(1, …, 1)` with the volume form `1` is the residue object of the positive units. -/
theorem atomOf_ones (l : ℕ) :
    atomOf (P := P) (S := S) defSharp (fun _ : Fin l => (1 : SignedValueGroup O)) 1 =
      (muGammaRES M₀ S).cls (unitsObj hv hs l) := by
  rw [atomOf_eq defSharp (ones_definable hmul l) _ (onesForm_definable hmul l)]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRES M₀ S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun x => ?_) 1
    (fun x => rfl) (fun x => ?_)
  · change ((∀ j, x j ≠ 0) ∧ lab ∘ x = fun _ => 1) ↔ x ∈ unitSet O v (Equiv.refl _) univ
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨u, rfl⟩ := exists_unitTuple_of_lab hv h0 (fun i => congrFun h1 i)
      exact ⟨u, mem_univ _, rfl⟩
    · rintro ⟨u, -, rfl⟩
      exact ⟨unitTuple_ne_zero u, funext fun i => lab_unitTuple hv u i⟩
  · rw [atomObject_form, Equiv.Perm.sign_one, map_one, mul_one]
    rfl

end Atoms


/-! ### The balance of the tensor product -/

section Balance

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance balAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance balSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G)
  (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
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
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Module F (Additive (PositiveRV O))] in
/-- **The balance of the tensor product over `K₊ μΓ^c[*]`**: `(c · 1) ⊗ 1 = 1 ⊗ (c · 1)`. -/
theorem tensor_finite (c : (muGammaFinite (J := JS) A F).Semiring) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
        separate hmul c ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
          (1 : (muGamma (J := JS) A F).Semiring)) =
      (1 : (muGammaRES M₀ S).Semiring) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
        GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => MuValueObject.IsFinite U) c := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  exact ((Algebra.TensorProduct.includeLeft (R := (muGammaFinite (J := JS) A F).Semiring)
      (S := (muGammaFinite (J := JS) A F).Semiring) (A := (muGammaRES M₀ S).Semiring)
      (B := (muGamma (J := JS) A F).Semiring)).commutes c).trans
    ((Algebra.TensorProduct.includeRight (R := (muGammaFinite (J := JS) A F).Semiring)
      (A := (muGammaRES M₀ S).Semiring) (B := (muGamma (J := JS) A F).Semiring)).commutes c).symm


omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Module F (Additive (PositiveRV O))] in
/-- **The residue point `[t]` and the value point `[vrv(t)]` are exchanged by the balance.** -/
theorem tensor_balPoint {t : RV0 O} (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
    (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = lab t}) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    ((muGammaRES M₀ S).cls (⟨MuGammaRVObject.point t ht ht0,
        MuGammaRVObject.point_isResidue t ht ht0⟩ : (muGammaRES M₀ S).Obj 0) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
          (1 : (muGamma (J := JS) A F).Semiring)) =
      (1 : (muGammaRES M₀ S).Semiring) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
        (muGamma (J := JS) A F).cls (MuValueObject.point (lab t) hc) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  have hfin : (MuValueObject.point (J := JS) (A := A) (lab t) hc).IsFinite :=
    (MuValueObject.isFinite_iff _).mpr fun _ =>
      (Set.finite_singleton (Fin.elim0 : Fin 0 → SignedValueGroup O)).subset
        fun x _ => funext fun i => i.elim0
  have h := tensor_finite interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul ((muGammaFinite (J := JS) A F).cls ⟨_, hfin⟩)
  rw [muGammaFiniteToRES_cls, finiteValue_point, atomOf_point defSharp laws sat ht ht0 hc] at h
  erw [GradedScissors.fullInclusion_cls] at h
  exact h

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Module F (Additive (PositiveRV O))] in
/-- The balance exchanges the residue point `[−1]` and the value point `[−1]`. -/
theorem tensor_balNeg :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    ((muGammaRES M₀ S).cls (⟨minusOnePoint neg, MuGammaRVObject.minusOnePoint_isResidue neg⟩ :
        (muGammaRES M₀ S).Obj 0) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
          (1 : (muGamma (J := JS) A F).Semiring)) =
      (1 : (muGammaRES M₀ S).Semiring) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
        (muGamma (J := JS) A F).cls (minusOnePointGamma hmul) := by
  have hl := signedLabel_signRep (O := O) (-1)
  have hc : A.Definable JS {w : Fin 1 → SignedValueGroup O |
      w 0 = lab (rv O (((-1 : ℤˣ) : ℤ) : K))} := by
    rw [hl]
    exact gdef_signElement hmul (-1)
  refine (tensor_balPoint interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul (signRep_mem neg (-1)) (signRep_ne_zero (-1)) hc).trans ?_
  rw [cls_point_congr_gamma F hc (gdef_signElement hmul (-1)) hl]

include hv hs in
omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] in
/-- The balance exchanges the positive units of degree `l` and the point `(1, …, 1)` of `Γ^l`. -/
theorem tensor_balPt (l : ℕ) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    ((muGammaRES M₀ S).cls (unitsObj hv hs l) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
          (1 : (muGamma (J := JS) A F).Semiring)) =
      (1 : (muGammaRES M₀ S).Semiring) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring]
        (muGamma (J := JS) A F).cls (onesObj hmul l) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  have hfin : (onesObj (A := A) hmul l).IsFinite :=
    (MuValueObject.isFinite_iff _).mpr fun _ => Set.finite_singleton _
  have h := tensor_finite interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul ((muGammaFinite (J := JS) A F).cls ⟨_, hfin⟩)
  rw [muGammaFiniteToRES_cls, finiteValue_ones, atomOf_ones defSharp laws sat hv hs hmul] at h
  erw [GradedScissors.fullInclusion_cls] at h
  exact h

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [Module F (Additive (PositiveRV O))] in
/-- The images of the two factors commute in the tensor product. -/
theorem tensor_hcomm (a : (muGammaRES M₀ S).Semiring) (b : (muGamma (J := JS) A F).Semiring) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    (a ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring] (1 : (muGamma (J := JS) A F).Semiring)) *
        ((1 : (muGammaRES M₀ S).Semiring) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring] b) =
      ((1 : (muGammaRES M₀ S).Semiring) ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring] b) *
        (a ⊗ₜ[(muGammaFinite (J := JS) A F).Semiring] (1 : (muGamma (J := JS) A F).Semiring)) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    one_mul, mul_one]

end Balance


/-! ### Quantifier elimination for finite sets of variables -/

section QEFin

variable [Field F] {J : Language} [J.Structure K] [J.Structure (Residue O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

omit [Field F] in
/-- Quantifier elimination for the sets of variables `Fin n` gives it for every finite set of
variables, by renaming the variables. -/
theorem qe_of_fin
    (qe : ∀ {n} (φ : SortedFormula J F (FullRVVariables S (Fin n))),
      ∃ q : SortedFormula J F (FullRVVariables S (Fin n)), q.IsQF ∧
        ∀ x, q.realize (canonicalStructure (L := J) O hO.out P) x ↔
          φ.realize (canonicalStructure (L := J) O hO.out P) x)
    {N : Type} [Finite N] (φ : SortedFormula J F (FullRVVariables S N)) :
    ∃ q : SortedFormula J F (FullRVVariables S N), q.IsQF ∧ ∀ x,
      q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x := by
  let _ := Fintype.ofFinite N
  let idx (t : TCsort) : FullRVVariables S N t ≃ FullRVVariables S (Fin (Fintype.card N)) t :=
    Equiv.sumCongr (Equiv.refl _) (match t with | .rv => Fintype.equivFin N | .vf => Equiv.refl _)
  obtain ⟨q, hq, same⟩ := qe (φ.relabel fun t => idx t)
  refine ⟨q.relabel (fun t => (idx t).symm), hq.relabel _, fun x => ?_⟩
  rw [SortedFormula.realize_relabel, same, SortedFormula.realize_relabel]
  have assignment : (fun t => (x t ∘ (idx t).symm) ∘ idx t) = x :=
    funext fun t => funext fun u => congrArg (x t) ((idx t).symm_apply_apply u)
  rw [assignment]

end QEFin

/-! ### The left inverse of `μΓD` -/

section Injective

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS JH : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] [JH.Structure (Residue O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

local instance injAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance injSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (lang : ValueLanguage (J := JG) G)
  (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)
  (pd : PowerDerivatives O P)
  (B : Set (Residue O)) (g : F → PositiveField K →* PositiveField K)
  (agrees : ∀ e, AgreesWithFieldPower O (g e) (P e))
  (units : ∀ e (x : PositiveField K), O.valuation (x : K) = 1 → O.valuation (g e x : K) = 1)
  (clamp : ∀ e t, ¬ IsPositiveRV O t → P e t = 0)
  (primitives : RVCoordinateDefinability (L := J) (JG := JG) (JH := JH) hO.out
    (G : Set (Additive O.ValueGroupˣ)) B (fun e γ => (e • Additive.ofMul γ).toMul) P)
  (base : ∀ t : S.carrier .rv,
    ((linearValueSection v hv s hs).encode t.val).1 ∈ (G : Set (Additive O.ValueGroupˣ)) ∧
    ((linearValueSection v hv s hs).encode t.val).2 ∈ B)
  (qe : ∀ {n} (φ : SortedFormula J F (FullRVVariables S (Fin n))),
    ∃ q : SortedFormula J F (FullRVVariables S (Fin n)), q.IsQF ∧
      ∀ x, q.realize (canonicalStructure (L := J) O hO.out P) x ↔
        φ.realize (canonicalStructure (L := J) O hO.out P) x)
  (gsat : ∀ m (Δ : Set (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m))),
    (∀ t : Finset (JG[[(G : Set (Additive O.ValueGroupˣ))]].Formula (Fin m)), (↑t : Set _) ⊆ Δ →
      ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ t, φ.Realize x) →
    ∃ x : Fin m → Additive O.ValueGroupˣ, ∀ φ ∈ Δ, φ.Realize x)
  (pull : ∀ {r} {D : Set (Fin r → Additive O.ValueGroupˣ)},
    (G : Set (Additive O.ValueGroupˣ)).Definable JG D →
      isRVSet (canonicalStructure (L := J) O hO.out P) S (positiveSharp O v D))
  (neg : rv O (-1) ∈ S.carrier .rv) (hres : ResidueFieldQE O J)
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
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (omin : IsOMinimal (K := Residue O) J)
  (constRank : HasConstantRankFibers J (Residue O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

include interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives
  base qe gsat pull neg hres trace cells smooth separate hmul omin constRank reps powers in
/-- **The weight is a left inverse of `μΓD`.** -/
theorem coverLift_leftInverse :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
      separate hmul
    ∃ L : (muGammaRV M₀ S).Semiring →+*
        (muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
          (muGamma (J := JS) A F).Semiring,
      Function.LeftInverse L (muGammaD hv hs powers reps interpret defSharp witness lang semi
        affine laws sat pd (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
    separate hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
    separate hmul
  let R := (muGammaFinite (J := JS) A F).Semiring
  let res : (muGammaRES M₀ S).Semiring →+*
      (muGammaRES M₀ S).Semiring ⊗[R] (muGamma (J := JS) A F).Semiring :=
    (Algebra.TensorProduct.includeLeft (R := R) (S := R)).toRingHom
  let val : (muGamma (J := JS) A F).Semiring →+*
      (muGammaRES M₀ S).Semiring ⊗[R] (muGamma (J := JS) A F).Semiring :=
    (Algebra.TensorProduct.includeRight (R := R)).toRingHom
  have balNeg : res ((muGammaRES M₀ S).cls (⟨minusOnePoint neg,
      MuGammaRVObject.minusOnePoint_isResidue neg⟩ : (muGammaRES M₀ S).Obj 0)) =
      val ((muGamma (J := JS) A F).cls (minusOnePointGamma hmul)) :=
    tensor_balNeg interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1)
      neg hres trace cells smooth T separate hmul
  have balPt : ∀ l, res ((muGammaRES M₀ S).cls (unitsObj hv hs l)) =
      val ((muGamma (J := JS) A F).cls (onesObj hmul l)) := fun l =>
    tensor_balPt hv hs interpret defSharp witness laws sat
      (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul l
  have hcomm : ∀ a b, res a * val b = val b * res a := fun a b =>
    tensor_hcomm interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1)
      neg hres trace cells smooth T separate hmul a b
  have balPoint : ∀ (t : RV0 O) (ht : t ∈ S.carrier .rv) (ht0 : t ≠ 0)
      (hc : A.Definable JS {w : Fin 1 → SignedValueGroup O | w 0 = signedLabel O hO.out t}),
      res ((muGammaRES M₀ S).cls ⟨MuGammaRVObject.point t ht ht0,
        MuGammaRVObject.point_isResidue t ht ht0⟩) =
      val ((muGamma (J := JS) A F).cls (MuValueObject.point (signedLabel O hO.out t) hc)) :=
    fun t ht ht0 hc => tensor_balPoint interpret defSharp witness laws sat
      (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul
      ht ht0 hc
  have reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
      isRVSet M₀ S (sharp M₀ (signedLabel O hO.out) D) → A.Definable JS D := fun hd =>
    definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base
      qe hd
  have decomp : ∀ {n : ℕ} (V : Set (Fin n → RV0 O)) (ω : (Fin n → RV0 O) → SignedValueGroup O),
      isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
        w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)} →
      (∀ x ∈ V, ∀ i, x i ≠ 0) → HasFiberedDecompositionWith S (formGraph V ω) (MonomialOn S) :=
    fun V ω hω hnz => lemma_3_17_monomial v hv s hs P S B g agrees units clamp powers primitives
      base reps qe gsat pull neg (formGraph V ω)
      (by rw [mixedValuePullback_formGraph]; exact hω) (fun q hq => hnz q.1 hq.1)
  obtain ⟨L, hL⟩ : ∃ L, L = coverLift (Tg := (muGammaRES M₀ S).Semiring ⊗[R] (muGamma (J := JS) A F).Semiring) interpret affine hmul laws sat neg
      hres trace cells smooth T separate witness omin constRank res val balNeg (lang.avoidance gsat) lang hv hs pull g
      agrees units clamp powers (fun t => (base t).1) (qe_of_fin qe) pd B primitives (fun t => (base t).2) reps
      balPt reflect decomp hcomm := ⟨_, rfl⟩
  have hval : L.comp (muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd) = val :=
    GradedScissors.semiringHom_ext _ fun U => by
      rw [RingHom.comp_apply, muGammaToRV_cls, hL]
      have h := coverLift_gammaValue (Tg := (muGammaRES M₀ S).Semiring ⊗[R] (muGamma (J := JS) A F).Semiring) interpret affine hmul laws sat neg hres trace
        cells smooth T separate witness omin constRank res val balNeg (lang.avoidance gsat) lang hv hs pull g agrees
        units clamp powers (fun t => (base t).1) (qe_of_fin qe) pd B primitives (fun t => (base t).2) reps balPt
        reflect decomp hcomm defSharp U
      exact h
  have hres : ∀ a, L (GradedScissors.fullInclusion (muGammaRV M₀ S)
      (fun U => MuGammaRVObject.IsResidue U) a) = res a := fun a => by
    rw [hL]
    have h := RingHom.congr_fun (coverLift_residue (Tg := (muGammaRES M₀ S).Semiring ⊗[R] (muGamma (J := JS) A F).Semiring) interpret affine hmul laws sat
      neg hres trace cells smooth T separate witness omin constRank res val balNeg (lang.avoidance gsat) lang hv hs
      pull g agrees units clamp powers (fun t => (base t).1) (qe_of_fin qe) pd B primitives
      (fun t => (base t).2) reps balPt reflect decomp hcomm balPoint) a
    rw [RingHom.comp_apply] at h
    exact h
  refine ⟨L, fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [muGammaD_tmul, map_mul]
    rw [hres a,
      show L (muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        b) = val b from RingHom.congr_fun hval b]
    change (a ⊗ₜ[R] 1) * ((1 : (muGammaRES M₀ S).Semiring) ⊗ₜ[R] b) = a ⊗ₜ[R] b
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

include interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives
  base qe gsat pull neg hres trace cells smooth separate hmul omin constRank reps powers in
/-- **Proposition 3.19, injectivity: `μΓD` is injective.** -/
theorem muGammaD_injective :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
      separate hmul
    Function.Injective (muGammaD hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul) := by
  obtain ⟨L, hL⟩ := coverLift_leftInverse hv hs powers reps interpret defSharp witness lang semi
    affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
    smooth T separate hmul omin constRank
  exact hL.injective

include interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives
  base qe gsat pull neg hres trace cells smooth separate hmul omin constRank reps powers in
/-- **Proposition 3.19: `μΓD` is an isomorphism** of graded semirings (a bijective homomorphism
of `K₊ μΓ^c[*]`-algebras). -/
theorem muGammaD_bijective :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T
      separate hmul
    Function.Bijective (muGammaD hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd (fun t => base_valueCoordinate hv hs t (base t).1) neg hres trace cells smooth T separate hmul) :=
  ⟨muGammaD_injective hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g
      agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul
      omin constRank,
    muGammaD_surjective hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B
      g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul⟩

end Injective

end IntegrationTCVF.Section3
