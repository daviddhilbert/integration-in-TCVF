module

public import TCVFSection3.Notation322
public import Section4.GradedEulerMaps
import all Section2.RVDefinableEquivalence
import all Section4.Objects
import all Section4.Scissors
import all Section4.Factors
import all Section4.ValueScissors
import all Section4.DegreeZeroInclusion

/-!
# §3.2 · The forgetful maps to `ℤ[X]`

Forgetting the volume forms gives homomorphisms of Grothendieck semirings into the first paper's
semirings, and composed with the graded Euler maps of the first paper's Lemma 4.22
(`GradedEuler.value`, `GradedEuler.residue`), graded ring homomorphisms into `ℤ[X]`.

* **`μΓ[*] → Γ[*]`**: an object `(I, μ)` of `μΓ[k]` goes to the tagged class of its underlying
  object of `Γ[k]` in the first paper's `K₊ Γ[*]` (`forgetValue`, `forgetValue_cls`). Isomorphisms,
  cuts, empty objects, the unit and products are respected: the pieces of a product are the
  products of the pieces (`pieceClass_product`).
* **`μΓRES[*] → RES[*]`**: an object of `μΓRES[k]` goes to the class of its underlying `RV`-set in
  the first paper's `K₊ RES[*]` (`forgetRES`, `forgetRES_cls`). A `Γ`-isomorphism is a definable
  bijection, and a product is the product set up to the reindexing of the coordinates.
* For a homomorphism `euler : K₊ Γ[*] → ℤ` (the first paper's `geometric` or `bounded`), the
  graded ring homomorphism `K μΓ[*] → ℤ[X]` sends `[(I, μ)]` of degree `k` to `euler([I]) X^k`
  (`eulerForgetValue`, `eulerForgetValue_rcls`); for `ordinary : K₊ RES[*] → ℤ`, the graded ring
  homomorphism `K μΓRES[*] → ℤ[X]` sends `[U]` of degree `k` to `ordinary([U]) X^k`
  (`eulerForgetRES`, `eulerForgetRES_rcls`).
* **Compatibility with `φ`** (Notation 3.22): the weight parts `U_t` partition `U`, so
  `Σ_t χ(U_t) = χ(U)` (`sum_weightEulerObj`) and the total integral of `φ_U = Σ_t χ(U_t) p_{|t|}` is
  `χ(U)` (`totalIntegral_phiFn`). Hence `φ` followed by `f X^k ↦ ε(f) X^k` (`eulerPoly`,
  Notation 3.28) is the forgetful map `K μΓRES[*] → ℤ[X]` (`eulerPoly_phiRing`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section4.ValueObject
open FirstOrder Set

set_option backward.isDefEq.respectTransparency false

/-! ### `μΓ[*] → Γ[*]` -/

section Value

variable {K F : Type*} [Field K] {O : ValuationSubring K}
  [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}

/-- The tagged class in `K₊ Γ[*]` of the underlying object of an object of `μΓ[k]`. -/
@[expose]
def forgetValueVal {k : ℕ} (U : MuValueObject (J := JS) A k) : SemiringOfSets (J := JS) A :=
  taggedValueClass A U.toValueObject

private theorem forgetValueVal_iso {k : ℕ} {U V : MuValueObject (J := JS) A k}
    (h : (muGamma (J := JS) A F).Iso U V) : forgetValueVal U = forgetValueVal V := by
  obtain ⟨Fh⟩ := h
  exact relation_sound (Relation.iso U.toValueObject V.toValueObject ⟨Fh.toEquiv, Fh.definable⟩)

private theorem forgetValueVal_restrict {k : ℕ} (U : MuValueObject (J := JS) A k)
    (B : Fin U.tags → Set (Fin k → SignedValueGroup O)) (hB : ∀ t, A.Definable JS (B t))
    (hBU : ∀ t, B t ⊆ U.piece t) :
    forgetValueVal (U.restrict B hB hBU) = ∑ t, pieceClass (B t) (hB t) :=
  taggedValueClass_eq_sum (U := (U.restrict B hB hBU).toValueObject)

private theorem forgetValueVal_cut {k : ℕ} {U V W : MuValueObject (J := JS) A k}
    (h : (muGamma (J := JS) A F).IsCut U V W) :
    forgetValueVal U = forgetValueVal V + forgetValueVal W := by
  obtain ⟨B, C, hB, hC, hBU, hCU, hdisj, hcover, hV, hW⟩ := h
  rw [← forgetValueVal_iso (F := F) hV, ← forgetValueVal_iso (F := F) hW, forgetValueVal_restrict,
    forgetValueVal_restrict, ← Finset.sum_add_distrib, forgetValueVal, taggedValueClass_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← pieceClass_cut (hB t) (hC t) (hdisj t)]
  congr 1
  exact (hcover t).symm

/-- The product of the underlying objects of `Γ[k]` and `Γ[l]`, piece by piece. -/
private def prodOver {k l : ℕ} (U : MuValueObject (J := JS) A k)
    (V : MuValueObject (J := JS) A l) : ValueObject.Over (J := JS) A (k + l) :=
  ⟨U.tags * V.tags, (U.data.prod V.data).piece, fun _ =>
    cartesian_definable (U.isDefinable _) (V.isDefinable _)⟩

private theorem forgetValueVal_prod {k l : ℕ} {U : MuValueObject (J := JS) A k}
    {V : MuValueObject (J := JS) A l} {W : MuValueObject (J := JS) A (k + l)}
    (h : (muGamma (J := JS) A F).IsProduct U V W) :
    forgetValueVal W = forgetValueVal U * forgetValueVal V := by
  obtain ⟨Fh⟩ := h
  have hiso : taggedValueClass A (prodOver U V) = forgetValueVal W :=
    relation_sound (Relation.iso (prodOver U V) W.toValueObject ⟨Fh.toEquiv, Fh.definable⟩)
  rw [← hiso, taggedValueClass_eq_sum, forgetValueVal, forgetValueVal, taggedValueClass_eq_sum,
    taggedValueClass_eq_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun t => ?_
  rw [← pieceClass_product]
  rfl

variable (F) in
/-- **The forgetful functor `μΓ[*] → Γ[*]`** on Grothendieck semirings. -/
def forgetValue : (muGamma (J := JS) A F).Semiring →+* SemiringOfSets (J := JS) A :=
  (muGamma (J := JS) A F).semiringLift forgetValueVal
    (fun h => forgetValueVal_iso h)
    (fun {_ U} h => (relation_sound (Relation.empty U.toValueObject h)).trans (map_zero _))
    (fun {U} h => by
      obtain ⟨p, hp, -⟩ := h
      exact (relation_sound (Relation.one U.toValueObject ⟨⟨⟨p⟩, hp⟩⟩)).trans (map_one _))
    (fun h => forgetValueVal_cut h) (fun h => forgetValueVal_prod h)

theorem forgetValue_cls {k : ℕ} (U : MuValueObject (J := JS) A k) :
    forgetValue F ((muGamma (J := JS) A F).cls U) = taggedValueClass A U.toValueObject := by
  simp [forgetValue, forgetValueVal, GradedScissors.semiringLift, GradedScissors.cls]

variable (F) in
/-- **The graded ring homomorphism `K μΓ[*] → ℤ[X]`**: the forgetful map followed by the first
paper's Lemma 4.22 for a homomorphism `euler : K₊ Γ[*] → ℤ`. -/
@[expose]
def eulerForgetValue (euler : SemiringOfSets (J := JS) A →+* ℤ) :
    (muGamma (J := JS) A F).Ring →+* Polynomial ℤ :=
  (muGamma (J := JS) A F).ringLift
    ((GradedEuler.value A euler).comp ((SemiringGroupification.of _).comp (forgetValue F)))

/-- `[(I, μ)] ↦ euler([I]) X^k`. -/
theorem eulerForgetValue_rcls (euler : SemiringOfSets (J := JS) A →+* ℤ) {k : ℕ}
    (U : MuValueObject (J := JS) A k) :
    eulerForgetValue F euler ((muGamma (J := JS) A F).rcls U) =
      Polynomial.C (euler (taggedValueClass A U.toValueObject)) * Polynomial.X ^ k := by
  rw [eulerForgetValue, GradedScissors.ringLift_rcls, RingHom.comp_apply, RingHom.comp_apply,
    forgetValue_cls]
  exact GradedEuler.value_class A euler U.toValueObject

end Value

/-! ### `μΓRES[*] → RES[*]` -/

section Residue

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
  {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)} {S : SortedSubstructure M}

local notation "lab" => signedLabel O hO.out

/-- The class in `K₊ RES[*]` of the underlying `RV`-set of an object of `μΓRES[k]`. -/
@[expose]
def forgetRESVal {k : ℕ} (U : (muGammaRES M S).Obj k) : ResidueSemiring M S lab :=
  residueClass U.1.toRVObject U.2

/-- **The forgetful functor `μΓRES[*] → RES[*]`** on Grothendieck semirings. -/
def forgetRES : (muGammaRES M S).Semiring →+* ResidueSemiring M S lab :=
  (muGammaRES M S).semiringLift forgetRESVal
    (fun {_ U V} h => by
      obtain ⟨Fh⟩ := h
      exact residue_class_iso _ _ _ _ ⟨Fh.toEquiv, Fh.definable⟩)
    (fun {_ _} h => residue_class_zero _ _ h)
    (fun {U} h => by
      obtain ⟨x, hx, -⟩ := h
      exact residue_class_one _ _ ⟨x, hx⟩)
    (fun {_ U V W} h => by
      obtain ⟨A, B, hA, hB, hAU, hBU, hdisj, hcov, ⟨FV⟩, ⟨FW⟩⟩ := h
      exact residue_class_cut _ _ _ U.2 V.2 W.2 A B hA hB hdisj hcov ⟨FV.toEquiv, FV.definable⟩
        ⟨FW.toEquiv, FW.definable⟩)
    (fun {_ _ U V W} h => by
      obtain ⟨Fh⟩ := h
      refine residue_class_product _ _ _ U.2 V.2 W.2 ?_
      exact (rv_reindex_equivalent M S (finSumFinEquiv (m := U.1.arity) (n := V.1.arity)).symm _
        (rv_product_definable U.1.definable V.1.definable)).trans ⟨Fh.toEquiv, Fh.definable⟩)

theorem forgetRES_cls {k : ℕ} (U : (muGammaRES M S).Obj k) :
    forgetRES ((muGammaRES M S).cls U) = residueClass U.1.toRVObject U.2 := by
  simp [forgetRES, forgetRESVal, GradedScissors.semiringLift, GradedScissors.cls]

/-- **The graded ring homomorphism `K μΓRES[*] → ℤ[X]`**: the forgetful map followed by the first
paper's Lemma 4.22 for `ordinary : K₊ RES[*] → ℤ`. -/
@[expose]
def eulerForgetRES (ordinary : ResidueSemiring M S lab →+* ℤ) :
    (muGammaRES M S).Ring →+* Polynomial ℤ :=
  (muGammaRES M S).ringLift
    ((GradedEuler.residue M S lab ordinary).comp ((SemiringGroupification.of _).comp forgetRES))

/-- `[U] ↦ ordinary([U]) X^k`. -/
theorem eulerForgetRES_rcls (ordinary : ResidueSemiring M S lab →+* ℤ) {k : ℕ}
    (U : (muGammaRES M S).Obj k) :
    eulerForgetRES ordinary ((muGammaRES M S).rcls U) =
      Polynomial.C (ordinary (residueClass U.1.toRVObject U.2)) * Polynomial.X ^ k := by
  rw [eulerForgetRES, GradedScissors.ringLift_rcls, RingHom.comp_apply, RingHom.comp_apply,
    forgetRES_cls]
  exact GradedEuler.residue_class M S lab ordinary U.1.toRVObject U.2

end Residue

/-! ### Compatibility with `φ` -/

section Phi

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

variable {F : Type*} [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG : Language} [JG.Structure O.ValueGroupˣ] {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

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
  (ordinary :
    ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The Euler characteristics of the weight parts of a residue object add up to its Euler
characteristic: the weight parts partition it. -/
theorem sum_weightEulerObj {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    ∑ t ∈ U.1.weights T separate witness U.2, weightEulerObj T separate witness ordinary t U =
      ordinary (residueClass U.1.toRVObject U.2) := by
  classical
  set A := U.1.weights T separate witness U.2
  let q : Fin A.card ≃ A := A.equivFin.symm
  let piece (i : Fin A.card) : Set (Fin U.1.arity → RV0 O) := U.1.weightSet (q i).1
  have hdisj : Pairwise fun i j => Disjoint (piece i) (piece j) := fun i j hij =>
    Set.disjoint_left.mpr fun _ ⟨_, e1⟩ ⟨_, e2⟩ =>
      hij (q.injective (Subtype.ext (e1.symm.trans e2)))
  have hcover : ⋃ i, piece i = U.1.toRVObject.carrier := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨_, h, _⟩ => h, fun hx => ⟨q.symm ⟨U.1.weightAt ⟨x, hx⟩,
      U.1.weightAt_mem_weights T separate witness U.2 _⟩, hx, ?_⟩⟩
    rw [Equiv.apply_symm_apply]
  rw [residue_class_partition U.1.toRVObject U.2 piece
    (fun i => U.1.isRVSet_weightSet T separate witness U.2 _) hdisj hcover, map_sum,
    ← Finset.sum_coe_sort A]
  exact (Fintype.sum_equiv q _ _ fun _ => rfl).symm

include base in
omit [LinearOrder F] in
/-- `ε(φ_U) = χ(U)`: the total integral of `Σ_t χ(U_t) p_{|t|}` is `Σ_t χ(U_t)`. -/
theorem totalIntegral_phiFn {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    EulerFn.totalIntegral χ hV (phiFn χ hV T separate witness ordinary U) =
      ordinary (residueClass U.1.toRVObject U.2) := by
  rw [← sum_weightEulerObj T separate witness ordinary U]
  unfold phiFn weightSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨x, rfl⟩ := (U.1.mem_weights T separate witness U.2 t).mp ht
  rw [map_zsmul, absPoint_of_mem χ hV
    (U.1.weight_mem_base T separate witness (G := Gm.toAddSubgroup) base U.2 x),
    EulerFn.totalIntegral_pt, smul_eq_mul, mul_one]

include base in
omit [LinearOrder F] in
/-- **`φ` followed by `f X^k ↦ ε(f) X^k` is the forgetful Euler map** `K μΓRES[*] → ℤ[X]`. -/
theorem eulerPoly_phiRing (x : (muGammaRES M₀ S).Ring) :
    eulerPoly χ hV (phiRing χ hV T separate witness ordinary base x) =
      eulerForgetRES ordinary x := by
  have h : (eulerPoly χ hV).comp (phiRing χ hV T separate witness ordinary base) =
      eulerForgetRES ordinary :=
    GradedScissors.ringHom_ext _ fun {k} U => by
      rw [RingHom.comp_apply, phiRing_rcls, eulerForgetRES_rcls, eulerPoly_apply]
      change (Polynomial.monomial k (phiFn χ hV T separate witness ordinary U)).map _ = _
      rw [Polynomial.map_monomial, totalIntegral_phiFn χ hV T separate witness ordinary base,
        Polynomial.C_mul_X_pow_eq_monomial]
  exact DFunLike.congr_fun h x

end Phi

end IntegrationTCVF.Section3
