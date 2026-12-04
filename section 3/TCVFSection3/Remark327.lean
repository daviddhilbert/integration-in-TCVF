module

public import TCVFSection3.RVFace
public import TCVFSection3.Proposition319
import all Section4.ValuePullback

/-!
# Remark 3.27 · `μΓD^db` is an isomorphism

`μΓD` restricts to an isomorphism
`μΓD^db : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ^db[*] → K₊ μΓRV^db[*]`.

* The finite objects are doubly bounded, so `K₊ μΓ^c[*]` maps to `K₊ μΓ^db[*]` (`finiteToDB`), and
  `K₊ μΓ^db[*]` is an algebra over it (`dbValueAlgebra`): the classes of finite objects are central,
  as they are in `K₊ μΓ[*]`, into which `K₊ μΓ^db[*]` injects (`muGammaDB_inclusion_injective`).
* **`K₊ μΓRES[*] ⊗ K₊ μΓ^db[*] → K₊ μΓRES[*] ⊗ K₊ μΓ[*]` is injective** (`tensorDB_injective`).
  The retraction `K₊ μΓ[*] → K₊ μΓ^db[*] ∪ {∞}` (`GradedScissors.faceRetraction`) gives a left
  inverse with values in `(K₊ μΓRES[*] ⊗ K₊ μΓ^db[*]) ∪ {∞}`: `u ⊗ x ↦ u ⊗ r(x)`, with `u ⊗ ∞ = ∞`
  unless `u = 0`. It is balanced over `K₊ μΓ^c[*]` because `K₊ μΓRES[*]` has no zero divisors and
  no nonzero elements with sum `0`, and the restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` and the map
  `K₊ μΓ^c[*] → K₊ μΓ^db[*]` vanish only at `0`: the nonemptiness of classes is a homomorphism to
  `{0, 1}` compatible with both (`resSupport_comp_restriction`, `dbSupport_comp_finiteToDB`).
* `μΓD` maps the image of `K₊ μΓRES[*] ⊗ K₊ μΓ^db[*]` into the image of the injective
  `K₊ μΓRV^db[*] → K₊ μΓRV[*]` (`muGammaRVdb_inclusion_injective`): the pullback of a doubly bounded
  object of `μΓ` is doubly bounded. This defines `μΓD^db` (`muGammaDdb`), with
  `j ∘ μΓD^db = μΓD ∘ (id ⊗ j)` (`dbInclusion_muGammaDdb`).
* `μΓD^db` is injective since `μΓD` and `id ⊗ j` are, and surjective since, by Lemma 3.17, the
  class of a doubly bounded object is a sum of products `[(U', 1)] · [(I, σ)^♯]` with `I` doubly
  bounded (`FiberedPiece.valueLabels_bounded`) (`muGammaDdb_bijective`).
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

/-! ### The semiring of supports -/

theorem Supp.one_add (a : Supp) : 1 + a = 1 := by
  obtain ⟨a⟩ := a
  cases a <;> rfl

open Classical in
theorem Supp.sum_const_one {α : Type*} [Fintype α] :
    ∑ _ : α, (1 : Supp) = if IsEmpty α then 0 else 1 := by
  classical
  by_cases h : IsEmpty α
  · rw [ite_eq_left h]
    exact Fintype.sum_empty _
  · rw [ite_eq_right h]
    obtain ⟨a⟩ := not_isEmpty_iff.mp h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    exact Supp.one_add _

/-! ### Finite objects and supports in `μΓ` -/

section Value

variable [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive O.ValueGroupˣ)]
  {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] [IsStrictOrderedRing F] in
/-- **A finite object of `μΓ` is doubly bounded.** -/
theorem MuValueObject.isDoublyBounded_of_isFinite {k : ℕ} {U : MuValueObject (J := JS) A k}
    (hU : U.IsFinite) : U.IsDoublyBounded := by
  have : ∀ t, Finite (U.piece t) := fun t => ((MuValueObject.isFinite_iff U).mp hU t).to_subtype
  have : Finite U.data.points := by
    change Finite (Σ t, U.piece t)
    infer_instance
  obtain ⟨γ, hγ⟩ := (Set.finite_range fun q : U.data.points × Fin k =>
    |Additive.ofMul (q.1.2.val q.2).2|).bddAbove
  exact ⟨γ, fun t x i => hγ ⟨(⟨t, x⟩, i), rfl⟩⟩

variable (F A) in
/-- **`K₊ μΓ^c[*] → K₊ μΓ^db[*]`**, induced by the inclusion. -/
@[expose]
def finiteToDB : (muGammaFinite (J := JS) A F).Semiring →+*
    ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).Semiring :=
  GradedScissors.semiringMap (muGammaFinite (J := JS) A F)
    ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U)
    (fun U => ⟨U.1, MuValueObject.isDoublyBounded_of_isFinite U.2⟩) id id id id id

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] in
theorem finiteToDB_cls {k : ℕ} (U : (muGammaFinite (J := JS) A F).Obj k) :
    finiteToDB F A ((muGammaFinite (J := JS) A F).cls U) =
      ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).cls
        ⟨U.1, MuValueObject.isDoublyBounded_of_isFinite U.2⟩ :=
  GradedScissors.semiringMap_cls (muGammaFinite (J := JS) A F)
    ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U)
    (fun U => ⟨U.1, MuValueObject.isDoublyBounded_of_isFinite U.2⟩) id id id id id U

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] in
/-- The inclusions `μΓ^c ⊆ μΓ^db ⊆ μΓ` compose to the inclusion `μΓ^c ⊆ μΓ`. -/
theorem dbInclusion_comp_finiteToDB :
    (GradedScissors.fullInclusion (muGamma (J := JS) A F)
      fun U => MuValueObject.IsDoublyBounded U).comp (finiteToDB F A) =
      GradedScissors.fullInclusion (muGamma (J := JS) A F) fun U => MuValueObject.IsFinite U :=
  GradedScissors.semiringHom_ext _ fun U => by
    rw [RingHom.comp_apply, finiteToDB_cls]
    exact (GradedScissors.fullInclusion_cls (muGamma (J := JS) A F) _ _).trans
      (GradedScissors.fullInclusion_cls (muGamma (J := JS) A F) _ U).symm

variable (F A) in
/-- Whether a class of `K₊ μΓ^c[*]` is nonempty. -/
abbrev finiteSupport : (muGammaFinite (J := JS) A F).Semiring →+* Supp :=
  GradedScissors.faceSupport (muGamma_emptyData (A := A) (F := F)) fun U => MuValueObject.IsFinite U

variable (F A) in
/-- Whether a class of `K₊ μΓ^db[*]` is nonempty. -/
abbrev dbSupport :
    ((muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U).Semiring →+* Supp :=
  GradedScissors.faceSupport (muGamma_emptyData (A := A) (F := F))
    fun U => MuValueObject.IsDoublyBounded U

omit [LinearOrder K] [IsStrictOrderedRing K] hO [IsStrictOrderedRing F] in
theorem dbSupport_comp_finiteToDB :
    (dbSupport F A).comp (finiteToDB F A) = finiteSupport (JS := JS) F A :=
  GradedScissors.semiringHom_ext _ fun U => by
    rw [RingHom.comp_apply, finiteToDB_cls, GradedScissors.faceSupport_cls]
    exact (GradedScissors.faceSupport_cls (C := muGamma (J := JS) A F)
      (Q := fun U => MuValueObject.IsFinite U) (muGamma_emptyData (A := A) (F := F)) U).symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
include hmul in
/-- **The support of `K₊ μΓ^c[*]` vanishes only at `0`.** -/
theorem eq_zero_of_finiteSupport {c : (muGammaFinite (J := JS) A F).Semiring}
    (hc : finiteSupport F A c = 0) : c = 0 :=
  GradedScissors.eq_zero_of_faceSupport (muGamma_emptyData (A := A) (F := F))
    (fun U V => ⟨⟨U.1.prod hmul V.1, MuValueObject.isFinite_prod hmul U.2 V.2⟩,
      fcls_prod F hmul U.1 V.1 U.2 V.2⟩)
    ⟨MuValueObject.point 1 (gdef_one hmul), MuValueObject.isFinite_point 1 (gdef_one hmul)⟩
    (fcls_point_one F (gdef_one hmul)) hc

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
include hmul in
/-- **`K₊ μΓ^c[*] → K₊ μΓ^db[*]` vanishes only at `0`.** -/
theorem eq_zero_of_finiteToDB {c : (muGammaFinite (J := JS) A F).Semiring}
    (hc : finiteToDB F A c = 0) : c = 0 := by
  refine eq_zero_of_finiteSupport hmul ?_
  rw [← dbSupport_comp_finiteToDB, RingHom.comp_apply, hc, map_zero]

end Value

/-! ### The tensor products -/

section Tensor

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

attribute [local instance] lambdaRingAdditiveStructure lambdaHomSignedStructure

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
  (orient : HasPeterzilStarchenkoOrientation (k := Residue O) J)

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "baseG" => (fun t => base_valueCoordinate hv hs t (And.left (base t)))
set_option quotPrecheck false in
local notation "DBΓ" => (muGamma (J := JS) A F).full fun U => MuValueObject.IsDoublyBounded U

/-- Whether a class of `K₊ μΓRES[*]` is nonempty. -/
abbrev resSupport : (muGammaRES M₀ S).Semiring →+* Supp :=
  GradedScissors.faceSupport (muGammaRV_emptyData (S := S)) fun U => MuGammaRVObject.IsResidue U

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
include laws sat in
/-- `K₊ μΓRES[*]` has no zero divisors and no nonzero elements with sum `0`. -/
theorem res_faceHyp :
    FaceHyp ((muGammaRV M₀ S).full fun U => MuGammaRVObject.IsResidue U).Semiring :=
  GradedScissors.faceHyp (C := muGammaRV M₀ S) (Q := fun U => MuGammaRVObject.IsResidue U)
    (muGammaRV_emptyData (S := S))
    (fun U V => ⟨⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩,
      (GradedScissors.cls_eq_mul (C := (muGammaRV M₀ S).full fun U => MuGammaRVObject.IsResidue U)
        (U := U) (V := V) (W := ⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩)
        (MuGammaRVObject.isomorphic_refl laws sat (U.1.prod V.1))).symm⟩)
    ⟨onePoint, onePoint_isResidue⟩
    (GradedScissors.cls_eq_one (C := (muGammaRV M₀ S).full fun U => MuGammaRVObject.IsResidue U)
      (U := ⟨onePoint, onePoint_isResidue⟩) onePoint_isUnit)

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
include interpret witness base in
/-- **The restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` preserves nonemptiness**: a finite object goes to
the sum of the classes of the atoms at its points, which are nonempty. -/
theorem resSupport_comp_restriction :
    (resSupport (S := S)).comp (muGammaFiniteToRES defSharp interpret laws sat witness baseG neg
      hres trace cells smooth T separate hmul) = finiteSupport F A := by
  classical
  refine GradedScissors.semiringHom_ext _ fun U => ?_
  rw [RingHom.comp_apply, muGammaFiniteToRES_cls]
  rw [show finiteSupport F A ((muGammaFinite (J := JS) A F).cls U) =
      if IsEmpty U.1.data.points then 0 else 1 from
    GradedScissors.faceSupport_cls (C := muGamma (J := JS) A F)
      (Q := fun U => MuValueObject.IsFinite U) (muGamma_emptyData (A := A) (F := F)) U]
  have hfin : ∀ t, Finite (U.1.data.piece t) := fun t =>
    ((MuValueObject.isFinite_iff U.1).mp U.2 t).to_subtype
  have : Finite U.1.data.points := by
    change Finite (Σ t, U.1.data.piece t)
    infer_instance
  let := Fintype.ofFinite U.1.data.points
  unfold finiteValue
  rw [finsum_eq_sum_of_fintype, map_sum]
  have h1 (p : U.1.data.points) :
      resSupport (S := S) (atomOf defSharp p.2.val (U.1.data.formAt p)) = 1 := by
    have hB := definable_singleton_of_finite interpret defSharp witness baseG
      (U.1.isDefinable p.1) ((MuValueObject.isFinite_iff U.1).mp U.2 p.1) p.2.property
    rw [atomOf_eq defSharp hB _ (definable_formAt_singleton U.1 p hB)]
    refine (GradedScissors.faceSupport_cls (C := muGammaRV M₀ S)
      (Q := fun U => MuGammaRVObject.IsResidue U) (muGammaRV_emptyData (S := S)) _).trans
      (ite_eq_right fun h => ?_)
    choose t ht0 htα using fun j => signedLabel_rep O hO.out (p.2.val j)
    have hmem : t ∈ sharp M₀ (signedLabel O hO.out) ({p.2.val} : Set _) :=
      ⟨fun j => ht0 j, funext htα⟩
    change sharp M₀ (signedLabel O hO.out) ({p.2.val} : Set _) = ∅ at h
    rw [h] at hmem
    exact hmem
  simp only [h1]
  exact Supp.sum_const_one

omit [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
include interpret witness base hmul in
/-- **The restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` vanishes only at `0`.** -/
theorem eq_zero_of_restriction {c : (muGammaFinite (J := JS) A F).Semiring}
    (hc : muGammaFiniteToRES defSharp interpret laws sat witness baseG neg hres trace cells smooth T
      separate hmul c = 0) : c = 0 := by
  refine eq_zero_of_finiteSupport hmul ?_
  rw [← resSupport_comp_restriction (hv := hv) (hs := hs) (interpret := interpret)
    (defSharp := defSharp) (witness := witness) (laws := laws) (sat := sat) (base := base)
    (neg := neg) (hres := hres) (trace := trace) (cells := cells) (smooth := smooth) (T := T)
    (separate := separate) (hmul := hmul), RingHom.comp_apply, hc, map_zero]

include interpret semi hmul in
/-- `K₊ μΓ^db[*]` as an algebra over `K₊ μΓ^c[*]`: the classes of finite objects are central, as
they are in `K₊ μΓ[*]`. -/
@[expose, instance_reducible]
def dbValueAlgebra :
    letI := finiteValueCommSemiring F hmul
    Algebra (muGammaFinite (J := JS) A F).Semiring (DBΓ).Semiring :=
  letI := finiteValueCommSemiring F hmul
  RingHom.toAlgebra' (finiteToDB F A) fun c x =>
    muGammaDB_inclusion_injective (A := A) (F := F) interpret semi hmul (by
      have hc := RingHom.congr_fun (dbInclusion_comp_finiteToDB (A := A) (F := F)) c
      rw [RingHom.comp_apply] at hc
      rw [map_mul, map_mul, hc]
      exact finite_central F hmul c _)

/-- The inclusion `K₊ μΓ^db[*] → K₊ μΓ[*]` as a homomorphism of `K₊ μΓ^c[*]`-algebras. -/
@[expose]
def dbValueAlgHom :
    letI := finiteValueCommSemiring F hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    (DBΓ).Semiring →ₐ[(muGammaFinite (J := JS) A F).Semiring] (muGamma (J := JS) A F).Semiring :=
  letI := finiteValueCommSemiring F hmul
  letI := dbValueAlgebra interpret semi hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  { GradedScissors.fullInclusion (muGamma (J := JS) A F)
      fun U => MuValueObject.IsDoublyBounded U with
    commutes' := fun c => RingHom.congr_fun (dbInclusion_comp_finiteToDB (A := A) (F := F)) c }

/-- `id ⊗ j : K₊ μΓRES[*] ⊗ K₊ μΓ^db[*] → K₊ μΓRES[*] ⊗ K₊ μΓ[*]`. -/
@[expose]
def tensorDB :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    (muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring] (DBΓ).Semiring →ₐ[
      (muGammaFinite (J := JS) A F).Semiring]
      (muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
        (muGamma (J := JS) A F).Semiring :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  letI := dbValueAlgebra interpret semi hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  Algebra.TensorProduct.map (AlgHom.id _ _) (dbValueAlgHom interpret semi hmul)

include interpret defSharp witness semi laws sat base neg hres trace cells smooth separate hmul in
/-- **`id ⊗ j : K₊ μΓRES[*] ⊗ K₊ μΓ^db[*] → K₊ μΓRES[*] ⊗ K₊ μΓ[*]` is injective.** With the
retraction `r : K₊ μΓ[*] → K₊ μΓ^db[*] ∪ {∞}`, the map `u ⊗ x ↦ u ⊗ r(x)`, where `u ⊗ ∞ = ∞` unless
`u = 0`, is a left inverse with values in `(K₊ μΓRES[*] ⊗ K₊ μΓ^db[*]) ∪ {∞}`. -/
theorem tensorDB_injective :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    Function.Injective (tensorDB hv hs interpret defSharp witness semi laws sat B base neg hres trace
      cells smooth T separate hmul) := by
  classical
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := dbValueAlgebra interpret semi hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  have : FaceHyp (DBΓ).Semiring := muGammaDB_faceHyp (A := A) (F := F) hmul
  have hRES := res_faceHyp (S := S) laws sat
  let r := GradedScissors.faceRetraction (muGamma_faceData (A := A) (F := F) interpret semi)
  have hr (y : (DBΓ).Semiring) : r (GradedScissors.fullInclusion (muGamma (J := JS) A F)
      (fun U => MuValueObject.IsDoublyBounded U) y) = Absorb.fin y := by
    have h := RingHom.congr_fun (GradedScissors.faceRetraction_fullInclusion
      (muGamma_faceData (A := A) (F := F) interpret semi)) y
    rw [RingHom.comp_apply] at h
    exact h
  let g : (muGammaRES M₀ S).Semiring → Absorb (DBΓ).Semiring →
      WithTop ((muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
        (DBΓ).Semiring) := fun u a =>
    match a with
    | .fin y => ((u ⊗ₜ y : (muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
        (DBΓ).Semiring) : WithTop _)
    | .top => if u = 0 then 0 else ⊤
  have g_fin (u : (muGammaRES M₀ S).Semiring) (y : (DBΓ).Semiring) :
      g u (.fin y) = ((u ⊗ₜ y : (muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
        (DBΓ).Semiring) : WithTop _) := rfl
  have g_top (u : (muGammaRES M₀ S).Semiring) : g u .top = if u = 0 then 0 else ⊤ := rfl
  have g_zero_left (a : Absorb (DBΓ).Semiring) : g 0 a = 0 := by
    cases a with
    | fin y => rw [g_fin, TensorProduct.zero_tmul, WithTop.coe_zero]
    | top => rw [g_top, ite_eq_left rfl]
  have g_zero_right (u : (muGammaRES M₀ S).Semiring) : g u 0 = 0 := by
    rw [Absorb.zero_def, g_fin, TensorProduct.tmul_zero, WithTop.coe_zero]
  have g_add_right (u : (muGammaRES M₀ S).Semiring) (a b : Absorb (DBΓ).Semiring) :
      g u (a + b) = g u a + g u b := by
    by_cases hu : u = 0
    · rw [hu, g_zero_left, g_zero_left, g_zero_left, add_zero]
    cases a with
    | fin y =>
      cases b with
      | fin y' => rw [Absorb.fin_add_fin, g_fin, g_fin, g_fin, TensorProduct.tmul_add,
          WithTop.coe_add]
      | top => rw [Absorb.add_top, g_top, ite_eq_right hu, WithTop.add_top]
    | top => rw [Absorb.top_add, g_top, ite_eq_right hu, WithTop.top_add]
  have g_add_left (u u' : (muGammaRES M₀ S).Semiring) (a : Absorb (DBΓ).Semiring) :
      g (u + u') a = g u a + g u' a := by
    cases a with
    | fin y => rw [g_fin, g_fin, g_fin, TensorProduct.add_tmul, WithTop.coe_add]
    | top =>
      rw [g_top, g_top, g_top]
      by_cases h : u + u' = 0
      · have hu := hRES.eq_zero_of_add_eq_zero u u' h
        have hu' := hRES.eq_zero_of_add_eq_zero u' u ((add_comm u' u).trans h)
        rw [ite_eq_left h, ite_eq_left hu, ite_eq_left hu', add_zero]
      · rw [ite_eq_right h]
        by_cases hu : u = 0
        · rw [hu, zero_add] at h
          rw [ite_eq_right h, WithTop.add_top]
        · rw [ite_eq_right hu, WithTop.top_add]
  let f : (muGammaRES M₀ S).Semiring →+ ((muGamma (J := JS) A F).Semiring →+
      WithTop ((muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
        (DBΓ).Semiring)) :=
    { toFun := fun u =>
        { toFun := fun x => g u (r x)
          map_zero' := by rw [map_zero, g_zero_right]
          map_add' := fun x x' => by rw [map_add, g_add_right] }
      map_zero' := AddMonoidHom.ext fun x => g_zero_left _
      map_add' := fun u u' => AddMonoidHom.ext fun x => g_add_left u u' _ }
  have hf : ∀ (c : (muGammaFinite (J := JS) A F).Semiring) (u : (muGammaRES M₀ S).Semiring)
      (x : (muGamma (J := JS) A F).Semiring), f (c • u) x = f u (c • x) := by
    intro c u x
    change g (c • u) (r x) = g u (r (c • x))
    have hc' : r (algebraMap (muGammaFinite (J := JS) A F).Semiring
        (muGamma (J := JS) A F).Semiring c) = Absorb.fin (finiteToDB F A c) := by
      have h := RingHom.congr_fun (dbInclusion_comp_finiteToDB (A := A) (F := F)) c
      rw [RingHom.comp_apply] at h
      exact (congrArg r h).symm.trans (hr _)
    rw [Algebra.smul_def c x, map_mul, hc']
    cases hx : r x with
    | fin y =>
      rw [Absorb.fin_mul_fin, g_fin, g_fin]
      have e : finiteToDB F A c * y = c • y := (Algebra.smul_def c y).symm
      rw [e]
      exact congrArg WithTop.some
        (TensorProduct.smul_tmul (R := (muGammaFinite (J := JS) A F).Semiring) c u y)
    | top =>
      rw [Absorb.fin_mul_top]
      by_cases hc : finiteToDB F A c = 0
      · have hc0 : c = 0 := eq_zero_of_finiteToDB hmul hc
        have hcu0 : c • u = 0 := by rw [Algebra.smul_def, hc0, map_zero, zero_mul]
        rw [ite_eq_left hc, g_fin, hcu0, TensorProduct.tmul_zero, WithTop.coe_zero]
        exact (g_top _).trans (ite_eq_left rfl)
      · rw [ite_eq_right hc, g_top, g_top]
        have hc0 : c ≠ 0 := fun h => hc (by rw [h, map_zero])
        have hρ : muGammaFiniteToRES defSharp interpret laws sat witness baseG neg hres trace cells
            smooth T separate hmul c ≠ 0 := fun h =>
          hc0 (eq_zero_of_restriction (hv := hv) (hs := hs) (interpret := interpret)
            (defSharp := defSharp) (witness := witness) (laws := laws) (sat := sat) (B := B)
            (base := base)
            (neg := neg) (hres := hres) (trace := trace) (cells := cells) (smooth := smooth) (T := T)
            (separate := separate) (hmul := hmul) h)
        have hcu : c • u = 0 ↔ u = 0 := by
          rw [Algebra.smul_def]
          exact ⟨fun h => (hRES.eq_zero_or_eq_zero_of_mul_eq_zero _ _ h).resolve_left hρ,
            fun h => by rw [h, mul_zero]⟩
        by_cases hu : u = 0
        · rw [ite_eq_left hu, ite_eq_left (hcu.mpr hu)]
        · rw [ite_eq_right hu, ite_eq_right (fun h => hu (hcu.mp h))]
  let Ψ := TensorProduct.liftAddHom (R := (muGammaFinite (J := JS) A F).Semiring) f hf
  have key : ∀ z, Ψ (tensorDB hv hs interpret defSharp witness semi laws sat B base neg hres trace
      cells smooth T separate hmul z) = (z : WithTop _) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u y =>
      simp only [tensorDB, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [TensorProduct.liftAddHom_tmul]
      change g u (r (GradedScissors.fullInclusion (muGamma (J := JS) A F)
        (fun U => MuValueObject.IsDoublyBounded U) y)) = _
      rw [hr, g_fin]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', WithTop.coe_add]
  intro z z' h
  have h' := congrArg Ψ h
  rw [key, key] at h'
  exact WithTop.coe_injective h'

/-! ### `μΓD^db` -/

set_option quotPrecheck false in
local notation "μΓD₀" => muGammaD hv hs powers reps interpret defSharp witness lang semi affine laws
  sat pd baseG neg hres trace cells smooth T separate hmul
set_option quotPrecheck false in
local notation "ιD" => tensorDB hv hs interpret defSharp witness semi laws sat B base neg hres trace
  cells smooth T separate hmul
set_option quotPrecheck false in
local notation "jRV" => GradedScissors.fullInclusion (muGammaRV M₀ S)
  fun U => MuGammaRVObject.IsDoublyBounded U

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The pullback `(D^♯, ω ∘ vrv)` of a doubly bounded set is doubly bounded. -/
theorem sharpObject_isDoublyBounded {k : ℕ} {D : Set (Fin k → SignedValueGroup O)}
    (hD : A.Definable JS D) (ω : D → SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : D, x.val = Fin.init v ∧ v (Fin.last k) = ω x}) {γ : Additive O.ValueGroupˣ}
    (hγ : ∀ α ∈ D, ∀ j, |Additive.ofMul (α j).2| ≤ γ) :
    (sharpObject defSharp hD ω hω).IsDoublyBounded :=
  ⟨γ, fun x j => hγ _ x.property.2 j⟩

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd in
/-- **The lift of a doubly bounded object of `μΓ` is in `K₊ μΓRV^db[*]`.** -/
theorem muGammaToRV_db_mem (y : (DBΓ).Semiring) :
    muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
      (GradedScissors.fullInclusion (muGamma (J := JS) A F)
        (fun U => MuValueObject.IsDoublyBounded U) y) ∈ (jRV).rangeS := by
  refine GradedScissors.mem_of_cls (DBΓ) ((muGammaToRV hv hs powers reps interpret defSharp
    witness lang semi affine laws sat pd).comp (GradedScissors.fullInclusion (muGamma (J := JS) A F)
      (fun U => MuValueObject.IsDoublyBounded U))) _ (fun U => ?_) y
  rw [RingHom.comp_apply, GradedScissors.fullInclusion_cls, muGammaToRV_cls]
  unfold gammaValue
  refine sum_mem fun t _ => ?_
  obtain ⟨γ, hγ⟩ := U.2
  exact RingHom.mem_rangeS.mpr ⟨(muGammaRVdb M₀ S).cls
    ⟨sharpObject defSharp (U.1.isDefinable t) (U.1.form t) (U.1.form_definable t),
      sharpObject_isDoublyBounded defSharp _ _ _ fun α hα j => hγ t ⟨α, hα⟩ j⟩,
    dbInclusion_cls _⟩

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B base neg hres
  trace cells smooth separate hmul in
/-- **`μΓD` maps the image of `K₊ μΓRES[*] ⊗ K₊ μΓ^db[*]` into `K₊ μΓRV^db[*]`.** -/
theorem muGammaD_tensorDB_mem :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    ∀ z, μΓD₀ (ιD z) ∈ (jRV).rangeS := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := dbValueAlgebra interpret semi hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul u y =>
    simp only [tensorDB, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rw [muGammaD_tmul]
    refine mul_mem (RingHom.mem_rangeS.mpr ⟨resToDB T separate witness u,
      RingHom.congr_fun (dbInclusion_comp_resToDB T separate witness) u⟩) ?_
    exact muGammaToRV_db_mem hv hs powers reps interpret defSharp witness lang semi affine laws sat
      pd y
  | add z z' hz hz' =>
    rw [map_add, map_add]
    exact add_mem hz hz'

/-- **Remark 3.27: the map
`μΓD^db : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ^db[*] → K₊ μΓRV^db[*]`**, `[U] ⊗ [I] ↦ [U × I^♯]`: the
restriction of `μΓD`, through the injective inclusion `K₊ μΓRV^db[*] → K₊ μΓRV[*]`. -/
@[expose]
def muGammaDdb :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    (muGammaRES M₀ S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring] (DBΓ).Semiring →+*
      (muGammaRVdb M₀ S).Semiring :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  letI := dbValueAlgebra interpret semi hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  letI := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  (RingEquiv.ofBijective (jRV).rangeSRestrict
    ⟨fun _ _ h => muGammaRVdb_inclusion_injective hv hs powers reps interpret semi laws sat B g agrees
        units clamp primitives base qe gsat pull neg (congrArg Subtype.val h),
      (jRV).rangeSRestrict_surjective⟩).symm.toRingHom.comp
    (((μΓD₀).toRingHom.comp (ιD).toRingHom).codRestrict (jRV).rangeS
      (muGammaD_tensorDB_mem hv hs powers reps interpret defSharp witness lang semi affine laws sat pd
        B base neg hres trace cells smooth T separate hmul))

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul in
/-- **`j ∘ μΓD^db = μΓD ∘ (id ⊗ j)`.** -/
theorem dbInclusion_muGammaDdb :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    ∀ z, jRV (muGammaDdb hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g
      agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul z) =
      μΓD₀ (ιD z) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := dbValueAlgebra interpret semi hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  intro z
  have h := congrArg Subtype.val ((RingEquiv.ofBijective (jRV).rangeSRestrict
    ⟨fun _ _ h => muGammaRVdb_inclusion_injective hv hs powers reps interpret semi laws sat B g agrees
        units clamp primitives base qe gsat pull neg (congrArg Subtype.val h),
      (jRV).rangeSRestrict_surjective⟩).apply_symm_apply
    ⟨μΓD₀ (ιD z), muGammaD_tensorDB_mem hv hs powers reps interpret defSharp witness lang semi affine
      laws sat pd B base neg hres trace cells smooth T separate hmul z⟩)
  rw [RingEquiv.ofBijective_apply] at h
  exact h

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin orient in
/-- **Remark 3.27, injectivity**: `μΓD` and `id ⊗ j` are injective. -/
theorem muGammaDdb_injective :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    Function.Injective (muGammaDdb hv hs powers reps interpret defSharp witness lang semi affine laws
      sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T
      separate hmul) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := dbValueAlgebra interpret semi hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  intro x y h
  have h' := congrArg (jRV) h
  rw [dbInclusion_muGammaDdb, dbInclusion_muGammaDdb] at h'
  exact tensorDB_injective hv hs interpret defSharp witness semi laws sat B base neg hres trace cells
    smooth T separate hmul (muGammaD_injective hv hs powers reps interpret defSharp witness lang semi
      affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells
      smooth T separate hmul omin orient h')

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul in
/-- **The class of a doubly bounded object with the identity label is in the image of
`μΓD ∘ (id ⊗ j)`**: the pieces `[(U', 1)] · [(I, σ)^♯]` of Lemma 3.17 have `I` doubly bounded. -/
theorem cls_ofSet_mem_tensorDB_range {n : ℕ} (V : Set (Fin n → RV0 O))
    (hV : isRVSet M₀ S V) (hnz : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    {γ : Additive O.ValueGroupˣ} (hb : ∀ y ∈ V, ∀ i, |labelValue O (y i)| ≤ γ) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet V hV hnz ω hω) ∈
      ((μΓD₀).toRingHom.comp (ιD).toRingHom).rangeS := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := dbValueAlgebra interpret semi hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  have hA : isRVSet M₀ S (mixedValuePullback O hO.out (formGraph V ω)) := by
    rw [mixedValuePullback_formGraph]
    exact hω
  obtain ⟨N, p, hmono, hdisj, hcover⟩ := lemma_3_17_monomial v hv s hs P S B g agrees units clamp
    powers primitives base reps qe gsat pull neg (formGraph V ω) hA (fun q hq => hnz q.1 hq.1)
  rw [formGraph_projection] at hcover
  have himg (i : Fin N) : (p i).map '' (p i).domain ⊆ V := fun y hy => by
    have h' : y ∈ ⋃ i, (p i).map '' (p i).domain := mem_iUnion.mpr ⟨i, hy⟩
    rw [hcover] at h'
    exact h'
  have hB (i : Fin N) : isRVSet M₀ S ((p i).map '' (p i).domain) :=
    isRVSet_image_of_graph (p i).map_definable
  rw [cls_ofSet_iUnion laws sat N hV hnz ω hω (fun i => (p i).map '' (p i).domain) hB himg hdisj
    hcover]
  refine sum_mem fun i _ => ?_
  obtain ⟨I, hI, σ, hσ, hIv, h⟩ := (p i).cls_eq_mul hv powers defSharp
    (definable_of_isRVSet_sharp hv hs powers interpret B g agrees units clamp primitives base qe)
    laws sat pd neg hnz hω (hmono i) (himg i) (hB i) _ _
  obtain ⟨β, hβ⟩ := FiberedPiece.valueLabels_bounded hv powers (hmono i) (himg i) hb
  have hIdb : (MuValueObject.single I hI σ hσ).IsDoublyBounded :=
    ⟨β, fun _ x j => hβ x.val (hIv ▸ x.property) j⟩
  have hres' : MuGammaRVObject.IsResidue (MuGammaRVObject.ofSet (p i).residueSet
      (p i).residueSet_definable
      (fun x hx j => ne_zero_of_positiveResidue ((p i).residueSet_pos x hx j)) (fun _ => 1)
      (isRVSet_unitForm (p i).residueSet_definable)) := by
    refine (rvObject_isResidue_iff _ _ _ _).mpr
      ((Set.finite_singleton (fun _ => (1 : SignedValueGroup O))).subset ?_)
    rintro _ ⟨x, rfl⟩
    exact funext fun j => signedLabel_of_positiveResidue ((p i).residueSet_pos _ x.property j)
  rw [h]
  refine RingHom.mem_rangeS.mpr ⟨(muGammaRES M₀ S).cls ⟨_, hres'⟩ ⊗ₜ
    (DBΓ).cls ⟨MuValueObject.single I hI σ hσ, hIdb⟩, ?_⟩
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tensorDB,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [muGammaD_tmul]
  erw [GradedScissors.fullInclusion_cls, GradedScissors.fullInclusion_cls]
  rw [muGammaToRV_cls]
  unfold gammaValue
  congr 1
  exact Fin.sum_univ_one _

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul in
/-- **The class of a doubly bounded object is in the image of `μΓD ∘ (id ⊗ j)`**: it is a sum of
pieces with injective labels, each isomorphic to the image of its label. -/
theorem cls_mem_tensorDB_range {k : ℕ} (W : MuGammaRVObject M₀ S k) (hW : W.IsDoublyBounded) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    (muGammaRV M₀ S).cls W ∈ ((μΓD₀).toRingHom.comp (ιD).toRingHom).rangeS := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := dbValueAlgebra interpret semi hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  obtain ⟨γ, hγ⟩ := hW
  obtain ⟨Nq, Q, hQ, hQW, hinj, -, hWs⟩ := exists_injective_pieces laws sat W
  rw [hWs]
  refine sum_mem fun i _ => ?_
  rw [GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S)
    (isomorphic_ofSet_imageForm laws sat _ (hinj i))]
  exact cls_ofSet_mem_tensorDB_range hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul _ _ _ _ _ (γ := γ)
    (by rintro _ ⟨x, rfl⟩ j; exact hγ ⟨x.val, hQW i x.property⟩ j)

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul in
/-- **Remark 3.27, surjectivity.** -/
theorem muGammaDdb_surjective :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    Function.Surjective (muGammaDdb hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul) := by
  let := finiteValueCommSemiring F hmul
  let := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  let := dbValueAlgebra interpret semi hmul
  let := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  let := rvAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
    separate hmul
  have hcls : ∀ {k : ℕ} (W : (muGammaRVdb M₀ S).Obj k), (muGammaRVdb M₀ S).cls W ∈
      (muGammaDdb hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul).rangeS := by
    intro k W
    obtain ⟨t, ht⟩ := RingHom.mem_rangeS.mp (cls_mem_tensorDB_range hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul W.1 W.2)
    refine RingHom.mem_rangeS.mpr ⟨t, muGammaRVdb_inclusion_injective hv hs powers reps interpret semi
      laws sat B g agrees units clamp primitives base qe gsat pull neg ?_⟩
    rw [dbInclusion_muGammaDdb, dbInclusion_cls]
    exact ht
  intro x
  obtain ⟨N, gs, rfl⟩ := GradedScissors.exists_sum_cls ((muGammaRV M₀ S).full
      fun U => MuGammaRVObject.IsDoublyBounded U)
    (fun U V => ⟨⟨U.1.prod V.1, MuGammaRVObject.prod_isDoublyBounded U.2 V.2⟩,
      (GradedScissors.cls_eq_mul (C := (muGammaRV M₀ S).full
        fun U => MuGammaRVObject.IsDoublyBounded U) (U := U) (V := V)
        (W := ⟨U.1.prod V.1, MuGammaRVObject.prod_isDoublyBounded U.2 V.2⟩)
        (MuGammaRVObject.isomorphic_refl laws sat (U.1.prod V.1))).symm⟩)
    ⟨onePoint, MuGammaRVObject.isDoublyBounded_of_degree_zero _⟩
    (GradedScissors.cls_eq_one (C := (muGammaRV M₀ S).full
      fun U => MuGammaRVObject.IsDoublyBounded U)
      (U := ⟨onePoint, MuGammaRVObject.isDoublyBounded_of_degree_zero _⟩) onePoint_isUnit) x
  exact RingHom.mem_rangeS.mp (sum_mem fun i _ => hcls (gs i).2)

include hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units
  clamp primitives base qe gsat pull neg hres trace cells smooth separate hmul omin orient in
/-- **Remark 3.27: `μΓD^db` is an isomorphism.** -/
theorem muGammaDdb_bijective :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat baseG neg hres trace cells smooth T
      separate hmul
    letI := dbValueAlgebra interpret semi hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    Function.Bijective (muGammaDdb hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul) :=
  ⟨muGammaDdb_injective hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul omin orient,
    muGammaDdb_surjective hv hs powers reps interpret defSharp witness lang semi affine laws sat pd B g agrees units clamp primitives base qe gsat pull neg hres trace cells smooth T separate hmul⟩

end Tensor

end IntegrationTCVF.Section3
