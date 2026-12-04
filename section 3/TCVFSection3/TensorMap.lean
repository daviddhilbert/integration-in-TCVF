module

public import TCVFSection3.FiniteInclusion
public import Mathlib.RingTheory.TensorProduct.Maps
import all Section4.ValuePullback

/-!
# Remark 3.18 · The map `μΓD`

The restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is the restriction of the lift `K₊ μΓ[*] → K₊ μΓRV[*]`
(`muGammaFiniteToRES_compat`): the pullback of a finite piece is the disjoint union of the atoms at
its points. Over the commutative semiring `K₊ μΓ^c[*]`, `K₊ μΓRES[*]` and `K₊ μΓ[*]` are algebras:
`K₊ μΓRES[*]` is commutative, and the classes of finite objects are central in `K₊ μΓ[*]`, since
`[-1]` is absorbed by finite objects of positive degree. The classes of residue objects are central
in `K₊ μΓRV[*]`, since `[-1]` acts as the identity on them in positive degree. So the map
`([U], [I]) ↦ [U × I^♯] = [U] · [I^♯]` induces the homomorphism of `K₊ μΓ^c[*]`-algebras

`μΓD : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*] → K₊ μΓRV[*]`

(`muGammaD`, `muGammaD_tmul`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.Polyhedral ValueObject FirstOrder Set
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace GradedScissors

universe u

variable (C : GradedScissors.{u})

/-- Two homomorphisms out of a presented Grothendieck semiring that agree on the classes are
equal. -/
theorem semiringHom_ext {R : Type*} [_root_.Semiring R] {f g : C.Semiring →+* R}
    (h : ∀ {k : ℕ} (U : C.Obj k), f (C.cls U) = g (C.cls U)) : f = g := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℕ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ C.Generator)) r, map_natCast, map_natCast,
      map_natCast]
  | grade1 g' => exact h g'.2
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- An element that commutes with every class commutes with every element. -/
theorem commute_of_cls {z : C.Semiring} (h : ∀ {k : ℕ} (U : C.Obj k), Commute z (C.cls U))
    (y : C.Semiring) : Commute z y := by
  obtain ⟨b, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℕ)) y
  induction b using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ C.Generator)) r, map_natCast]
    exact (Nat.cast_commute r z).symm
  | grade1 g' => exact h g'.2
  | mul a b ha hb =>
    rw [map_mul]
    exact ha.mul_right hb
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_right hb

/-- The image of a homomorphism out of a presented semiring is central as soon as the images of
the classes are. -/
theorem commute_map_of_cls {D : GradedScissors.{u}} {R : Type*} [_root_.Semiring R]
    (f : D.Semiring →+* R) (h : ∀ {k : ℕ} (U : D.Obj k) (y : R), Commute (f (D.cls U)) y)
    (x : D.Semiring) (y : R) : Commute (f x) y := by
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (D.Rel ℕ)) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ D.Generator)) r, map_natCast, map_natCast]
    exact Nat.cast_commute r y
  | grade1 g' => exact h g'.2 y
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact ha.mul_left hb
  | add a b ha hb =>
    rw [map_add, map_add]
    exact ha.add_left hb

theorem fullInclusion_cls (P : ∀ {k}, C.Obj k → Prop) {k : ℕ} (U : (C.full P).Obj k) :
    C.fullInclusion P ((C.full P).cls U) = C.cls U.1 :=
  semiringMap_cls (C.full P) C (fun U => U.1) id id id id id U

end GradedScissors

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Central classes -/

section Central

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

include laws sat neg hres trace cells smooth separate witness in
/-- The class of a residue object commutes with every class of `K₊ μΓRV[*]`: the exchange rule,
and `[-1]` acts as the identity on residue objects of positive degree. -/
theorem cls_residue_commute {k l : ℕ}
    (W : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k) (hW : W.IsResidue)
    (Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S l) :
    Commute ((muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls W)
      ((muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls Y) := by
  change _ * _ = _ * _
  rw [exchange laws sat neg W Y, cls_minusOnePoint_pow laws sat neg]
  rcases Nat.even_or_odd (k * l) with he | ho
  · rw [he.neg_one_pow, cls_signPoint_one, one_mul]
  · have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at ho
    rw [ho.neg_one_pow, ← mul_assoc]
    change (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls (minusOnePoint neg) *
        (muGammaRV (canonicalStructure (L := J) O hO.out P) S).cls Y * _ = _
    rw [cls_point_mul_comm laws sat, mul_assoc]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [cls_minusOne_mul_residue laws sat neg hres trace cells smooth T separate witness W hW]

include laws sat neg hres trace cells smooth separate witness in
/-- The image of `K₊ μΓRES[*]` is central in `K₊ μΓRV[*]`. -/
theorem residue_central
    (z : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring)
    (y : (muGammaRV (canonicalStructure (L := J) O hO.out P) S).Semiring) :
    Commute (GradedScissors.fullInclusion (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
      (fun U => MuGammaRVObject.IsResidue U) z) y :=
  GradedScissors.commute_map_of_cls _ (fun U y => by
    erw [resInclusion_cls]
    exact GradedScissors.commute_of_cls _ (fun Y =>
      cls_residue_commute laws sat neg hres trace cells smooth T separate witness U.1 U.2 Y) y) z y

end Central

section CentralValue

variable [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  [Module 𝕂 (Additive O.ValueGroupˣ)]
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- The inclusion `K₊ μΓ^c[*] → K₊ μΓ[*]` on classes. -/
theorem finiteInclusion_cls {k : ℕ} (U : (muGammaFinite (J := JS) A 𝕂).Obj k) :
    GradedScissors.fullInclusion (muGamma (J := JS) A 𝕂) (fun U => MuValueObject.IsFinite U)
      ((muGammaFinite (J := JS) A 𝕂).cls U) = (muGamma (J := JS) A 𝕂).cls U.1 :=
  GradedScissors.semiringMap_cls ((muGamma (J := JS) A 𝕂).full fun U => MuValueObject.IsFinite U)
    (muGamma (J := JS) A 𝕂) (fun U => U.1) id id id id id U

omit [LinearOrder K] [IsStrictOrderedRing K] in
include hmul in
/-- The class of a finite object commutes with every class of `K₊ μΓ[*]`. -/
theorem cls_finite_commute {k l : ℕ} (W : MuValueObject (J := JS) A k) (hW : W.IsFinite)
    (Y : MuValueObject (J := JS) A l) :
    Commute ((muGamma A 𝕂).cls W) ((muGamma A 𝕂).cls Y) := by
  change _ * _ = _ * _
  rw [exchange_gamma 𝕂 hmul W Y, cls_minusOnePointGamma_pow 𝕂 hmul]
  rcases Nat.even_or_odd (k * l) with he | ho
  · rw [he.neg_one_pow, cls_signPointGamma_one, one_mul]
  · have hk : k ≠ 0 := fun h => by simp [h] at ho
    rw [ho.neg_one_pow, ← mul_assoc, cls_point_mul_comm_gamma 𝕂 hmul, mul_assoc]
    congr 1
    have h := congrArg (GradedScissors.fullInclusion (muGamma (J := JS) A 𝕂)
      (fun U => MuValueObject.IsFinite U)) (fcls_prod_signPoint 𝕂 hmul W hW (-1) (fun h => absurd h hk))
    rw [finiteInclusion_cls, finiteInclusion_cls, cls_prod_gamma 𝕂 hmul] at h
    rw [← cls_point_mul_comm_gamma 𝕂 hmul] at h
    exact h

omit [LinearOrder K] [IsStrictOrderedRing K] in
include hmul in
/-- The image of `K₊ μΓ^c[*]` is central in `K₊ μΓ[*]`. -/
theorem finite_central (x : (muGammaFinite (J := JS) A 𝕂).Semiring)
    (y : (muGamma (J := JS) A 𝕂).Semiring) :
    Commute (GradedScissors.fullInclusion (muGamma (J := JS) A 𝕂)
      (fun U => MuValueObject.IsFinite U) x) y :=
  GradedScissors.commute_map_of_cls _ (fun U y => by
    erw [finiteInclusion_cls]
    exact GradedScissors.commute_of_cls _ (fun Y => cls_finite_commute 𝕂 hmul U.1 U.2 Y) y) x y

end CentralValue

/-! ### The restriction is the restriction of the lift -/

section Compat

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
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}
  (reps : ∀ γ : G, positiveRVToRV0 O (s γ.val).toMul ∈ S.carrier .rv)

local instance compatAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance compatSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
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

include interpret witness base laws sat in
omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive ↥(PositiveRV O))] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
/-- The image in `K₊ μΓRV[*]` of the image in `K₊ μΓRES[*]` of a finite object is its lift: the
pullback of a finite piece is the disjoint union of the atoms at its points. -/
theorem finiteValue_inclusion {k : ℕ} (U : MuValueObject (J := JS) A k) (hU : U.IsFinite) :
    GradedScissors.fullInclusion (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
        (fun U => MuGammaRVObject.IsResidue U) (finiteValue defSharp U) =
      gammaValue defSharp U := by
  classical
  have hfin : ∀ t, Finite (U.data.piece t) := fun t =>
    ((MuValueObject.isFinite_iff U).mp hU t).to_subtype
  let : ∀ t, Fintype (U.data.piece t) := fun t => Fintype.ofFinite _
  unfold finiteValue gammaValue
  rw [finsum_eq_sum_of_fintype, map_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  let e : Fin (Nat.card (U.data.piece t)) ≃ U.data.piece t := (Finite.equivFin (U.data.piece t)).symm
  have hB (i : Fin (Nat.card (U.data.piece t))) :
      A.Definable JS ({(e i).val} : Set (Fin k → SignedValueGroup O)) :=
    definable_singleton_of_finite interpret defSharp witness base (U.isDefinable t)
      ((MuValueObject.isFinite_iff U).mp hU t) (e i).property
  have hsub (i : Fin (Nat.card (U.data.piece t))) :
      ({(e i).val} : Set (Fin k → SignedValueGroup O)) ⊆ U.piece t :=
    Set.singleton_subset_iff.mpr (e i).property
  have hdisj : Pairwise fun i j : Fin (Nat.card (U.data.piece t)) =>
      Disjoint ({(e i).val} : Set (Fin k → SignedValueGroup O)) {(e j).val} :=
    fun i j hij => Set.disjoint_singleton.mpr fun h => hij (e.injective (Subtype.ext h))
  have hcover : ⋃ i, ({(e i).val} : Set (Fin k → SignedValueGroup O)) = U.piece t := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  have hωB (i : Fin (Nat.card (U.data.piece t))) :
      A.Definable JS {w : Fin (k + 1) → SignedValueGroup O |
        ∃ x : ({(e i).val} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init w ∧
          w (Fin.last k) = U.form t ⟨x.val, hsub i x.property⟩} := by
    convert definable_formAt_singleton U ⟨t, e i⟩ (hB i) using 1
    ext w
    constructor
    · rintro ⟨x, hx, hw⟩
      exact ⟨x, hx, hw.trans (U.form_congr rfl x.property _ _)⟩
    · rintro ⟨x, hx, hw⟩
      exact ⟨x, hx, hw.trans (U.form_congr rfl x.property.symm _ _)⟩
  rw [cls_sharpObject_iUnion defSharp laws sat (U.isDefinable t) (U.form t) (U.form_definable t)
    (fun i => {(e i).val}) hB hsub hdisj hcover hωB]
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [atomOf_eq defSharp (hB i) _ (definable_formAt_singleton U ⟨t, e i⟩ (hB i))]
  erw [resInclusion_cls]
  apply GradedScissors.cls_eq_of_iso (C := muGammaRV (canonicalStructure (L := J) O hO.out P) S)
  refine MuGammaRVObject.isomorphic_of_reindex laws sat _ _ (Equiv.refl _) (fun _ => Iff.rfl) 1
    (fun _ => rfl) (fun x => ?_)
  rw [Equiv.Perm.sign_one, map_one, mul_one, sharpObject_form, sharpForm_of_mem _ x.property.2]
  erw [atomObject_form defSharp (hB i) _ (definable_formAt_singleton U ⟨t, e i⟩ (hB i))]
  exact U.form_congr rfl x.property.2 _ _

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hv hs powers reps lang semi affine pd in
/-- **The restriction `K₊ μΓ^c[*] → K₊ μΓRES[*]` is the restriction of the lift
`K₊ μΓ[*] → K₊ μΓRV[*]` of Remark 3.18.** -/
theorem muGammaFiniteToRES_compat :
    (GradedScissors.fullInclusion (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
        (fun U => MuGammaRVObject.IsResidue U)).comp
      (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
        separate hmul) =
      (muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd).comp
        (GradedScissors.fullInclusion (muGamma (J := JS) A F) (fun U => MuValueObject.IsFinite U)) :=
  GradedScissors.semiringHom_ext _ fun U => by
    rw [RingHom.comp_apply, RingHom.comp_apply]
    erw [muGammaFiniteToRES_cls, finiteInclusion_cls]
    rw [muGammaToRV_cls]
    exact finiteValue_inclusion interpret defSharp witness laws sat base U.1 U.2

/-! ### The algebras over `K₊ μΓ^c[*]` and the map `μΓD` -/

/-- `K₊ μΓRES[*]` as an algebra over `K₊ μΓ^c[*]`, through the restriction. -/
@[expose, instance_reducible]
def residueAlgebra :
    letI := finiteValueCommSemiring F hmul
    Algebra (muGammaFinite (J := JS) A F).Semiring
      (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  letI := finiteValueCommSemiring F hmul
  RingHom.toAlgebra' (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace
    cells smooth T separate hmul) fun _ x => GradedScissors.semiring_mul_comm _
      (fun U V => cls_res_mul_comm laws sat neg hres trace cells smooth T separate witness U V) _ x

/-- `K₊ μΓ[*]` as an algebra over `K₊ μΓ^c[*]`: the classes of finite objects are central. -/
@[expose, instance_reducible]
def valueAlgebra :
    letI := finiteValueCommSemiring F hmul
    Algebra (muGammaFinite (J := JS) A F).Semiring (muGamma (J := JS) A F).Semiring :=
  letI := finiteValueCommSemiring F hmul
  RingHom.toAlgebra' (GradedScissors.fullInclusion (muGamma (J := JS) A F)
    (fun U => MuValueObject.IsFinite U)) fun c x => finite_central F hmul c x

/-- `K₊ μΓRV[*]` as an algebra over `K₊ μΓ^c[*]`: the classes of residue objects are central. -/
@[expose, instance_reducible]
def rvAlgebra :
    letI := finiteValueCommSemiring F hmul
    Algebra (muGammaFinite (J := JS) A F).Semiring
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  letI := finiteValueCommSemiring F hmul
  RingHom.toAlgebra' ((GradedScissors.fullInclusion (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
      (fun U => MuGammaRVObject.IsResidue U)).comp
    (muGammaFiniteToRES defSharp interpret laws sat witness base neg hres trace cells smooth T
      separate hmul)) fun _ x => residue_central laws sat neg hres trace cells smooth T separate
        witness _ x

/-- The inclusion `K₊ μΓRES[*] → K₊ μΓRV[*]` as a homomorphism of `K₊ μΓ^c[*]`-algebras. -/
@[expose]
def residueAlgHom :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →ₐ[(muGammaFinite (J := JS) A F).Semiring]
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  { GradedScissors.fullInclusion (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
      (fun U => MuGammaRVObject.IsResidue U) with
    commutes' := fun _ => rfl }

include hv hs powers reps lang semi affine pd in
/-- The lift `K₊ μΓ[*] → K₊ μΓRV[*]` as a homomorphism of `K₊ μΓ^c[*]`-algebras. -/
@[expose]
def valueAlgHom :
    letI := finiteValueCommSemiring F hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    (muGamma (J := JS) A F).Semiring →ₐ[(muGammaFinite (J := JS) A F).Semiring]
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  letI := finiteValueCommSemiring F hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  { muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd with
    commutes' := fun c => (RingHom.congr_fun (muGammaFiniteToRES_compat hv hs powers reps interpret
      defSharp witness lang semi affine laws sat pd base neg hres trace cells smooth T separate
      hmul) c).symm }

include hv hs powers reps lang semi affine pd in
/-- **Remark 3.18: the map
`μΓD : K₊ μΓRES[*] ⊗_{K₊ μΓ^c[*]} K₊ μΓ[*] → K₊ μΓRV[*]`**, `[U] ⊗ [I] ↦ [U] · [I^♯] = [U × I^♯]`,
a homomorphism of `K₊ μΓ^c[*]`-algebras. -/
@[expose]
def muGammaD :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring ⊗[(muGammaFinite (J := JS) A F).Semiring]
        (muGamma (J := JS) A F).Semiring →ₐ[(muGammaFinite (J := JS) A F).Semiring]
      (muGammaRV (canonicalStructure (L := J) O hO.out P) S).Semiring :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  Algebra.TensorProduct.lift
    (residueAlgHom interpret defSharp witness laws sat base neg hres trace cells smooth T separate
      hmul)
    (valueAlgHom hv hs powers reps interpret defSharp witness lang semi affine laws sat pd base neg
      hres trace cells smooth T separate hmul)
    fun x _ => residue_central laws sat neg hres trace cells smooth T separate witness x _

theorem muGammaD_tmul
    (a : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring)
    (b : (muGamma (J := JS) A F).Semiring) :
    letI := finiteValueCommSemiring F hmul
    letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
    letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
      separate hmul
    muGammaD hv hs powers reps interpret defSharp witness lang semi affine laws sat pd base neg hres
        trace cells smooth T separate hmul (a ⊗ₜ b) =
      GradedScissors.fullInclusion (muGammaRV (canonicalStructure (L := J) O hO.out P) S)
          (fun U => MuGammaRVObject.IsResidue U) a *
        muGammaToRV hv hs powers reps interpret defSharp witness lang semi affine laws sat pd b :=
  letI := finiteValueCommSemiring F hmul
  letI := residueAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  letI := valueAlgebra (A := A) (JS := JS) (F := F) hmul
  letI := rvAlgebra interpret defSharp witness laws sat base neg hres trace cells smooth T
    separate hmul
  Algebra.TensorProduct.lift_tmul _ _ _ a b

end Compat

end IntegrationTCVF.Section3
