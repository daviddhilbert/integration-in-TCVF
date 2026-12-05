module

public import TCVFSection3.ResidueWeights
public import Section4.ValueFactorMap
import all Section4.ValuePullback
import all Section4.Objects
import all Section4.Scissors

/-!
# The residue classes of boxes

The pullback `γ^♯` of a point `γ ∈ Γ^k` is the box of the tuples with the signed values of a point
`a ∈ γ^♯` over the base (`rvBox`). It is the product of `k` boxes of dimension `1`, each of which is
isomorphic to `1^♯` by a multiplication, so its class in the first paper's `K₊ RES[*]` is the
`k`-th power of the class of the unit line `1^♯` (`residueClass_box`, with `unitLineClass`).
Consequently, for a semiring homomorphism `ordinary : K₊ RES[*] → ℤ`, the points of weight class `t` of an
atom of degree `k` have Euler characteristic `ordinary 1^♯ ^ k` if `t` is the weight class of the
atom and `0` otherwise (`weightEulerObj_atom`); under the first paper's hypothesis
`ordinary 1^♯ = -1` this is `(-1)^k`, as used in `TCVFSection3.FiniteInclusion`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F' : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

section Boxes

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

variable (O) in
/-- The box of the tuples with the signed values of `a`. -/
@[expose]
def rvBox {k : ℕ} (a : Fin k → RV0 O) : Set (Fin k → RV0 O) :=
  {x | ∀ i, signedValue O hO.out (x i) = signedValue O hO.out (a i)}

theorem isRVSet_rvBox {k : ℕ} (a : Fin k → RV0 O) (ha : ∀ i, a i ∈ S.carrier .rv) :
    isRVSet (canonicalStructure (L := J) O hO.out P) S (rvBox O a) := by
  have := isRVSet_iInter (S := S) fun i : Fin k =>
    isRVSet_signedValue_eq_param (S := S) i (a i) (ha i)
  convert this using 1
  ext x
  simp only [rvBox, mem_ofPred_eq, mem_iInter]

theorem mem_rvBox_iff {k : ℕ} {a : Fin k → RV0 O} (ha0 : ∀ i, a i ≠ 0) {x : Fin k → RV0 O} :
    x ∈ rvBox O a ↔ ∀ i, x i ≠ 0 ∧ signedLabel O hO.out (x i) = signedLabel O hO.out (a i) := by
  refine forall_congr' fun i => ?_
  rw [← signedLabel_coe O hO.out (ha0 i)]
  exact signedValue_eq_coe_iff

theorem rvBox_ne_zero {k : ℕ} {a : Fin k → RV0 O} (ha0 : ∀ i, a i ≠ 0) :
    ∀ x ∈ rvBox O a, ∀ i, x i ≠ 0 :=
  fun _ hx i => ((mem_rvBox_iff ha0).mp hx i).1

/-- The box as an object of `RV[k]` with the identity label. -/
@[expose]
def boxObject {k : ℕ} (a : Fin k → RV0 O) (ha : ∀ i, a i ∈ S.carrier .rv) (ha0 : ∀ i, a i ≠ 0) :
    RVObject (canonicalStructure (L := J) O hO.out P) S k :=
  setRVObject (rvBox O a) (isRVSet_rvBox a ha) (rvBox_ne_zero ha0)

theorem boxObject_isResidue {k : ℕ} (a : Fin k → RV0 O) (ha : ∀ i, a i ∈ S.carrier .rv)
    (ha0 : ∀ i, a i ≠ 0) :
    (boxObject (S := S) a ha ha0).IsResidue _ S (signedLabel O hO.out) := by
  refine (rvObject_isResidue_iff _ _ _ _).mpr ((Set.finite_singleton (signedLabel O hO.out ∘ a)).subset ?_)
  rintro _ ⟨x, rfl⟩
  exact funext fun i => ((mem_rvBox_iff ha0).mp x.property i).2

/-- A coordinatewise multiplication between two definable sets is a definable bijection. -/
theorem rvDefinablyEquivalent_of_scale {n : ℕ} {A B : Set (Fin n → RV0 O)}
    (hA : isRVSet (canonicalStructure (L := J) O hO.out P) S A)
    (c : Fin n → RV0 O) (hc0 : ∀ i, c i ≠ 0)
    (hgraph : isRVSet (canonicalStructure (L := J) O hO.out P) S
      (mapGraph fun (t : Fin n → RV0 O) i => c i * t i))
    (hmap : ∀ t, t ∈ A ↔ (fun i => c i * t i) ∈ B) :
    RVDefinablyEquivalent (canonicalStructure (L := J) O hO.out P) S.carrier A B :=
  ⟨scaleEquiv c hc0 hmap, definable_scaleEquiv hA c hc0 hgraph hmap⟩

/-- Reindexing the coordinates is a definable bijection. -/
theorem rvDefinablyEquivalent_reindex {I I' : Type} [Finite I] [Finite I'] (e : I ≃ I')
    {D : Set (I → RV0 O)} (hD : isRVSet (canonicalStructure (L := J) O hO.out P) S D) :
    RVDefinablyEquivalent (canonicalStructure (L := J) O hO.out P) S.carrier D
      {y : I' → RV0 O | y ∘ e ∈ D} :=
  rv_reindex_equivalent _ S e.symm D hD

variable {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (he : A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O)))

/-- The first paper's unit line `1^♯` in `K₊ RES[1]`. -/
@[expose]
def unitLineClass : ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) :=
  residueClass (GeneralizedEuler.Section4.sharpObject (canonicalStructure (L := J) O hO.out P) S
    (signedLabel O hO.out) {1} (defSharp he))
    (sharp_residue (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) A
      (fun {_} {_} h => defSharp h) {1} (Set.finite_singleton _) he)

/-- A box of dimension `1` has the class of the unit line. -/
theorem residueClass_box_one (b : Fin 1 → RV0 O) (hb : ∀ i, b i ∈ S.carrier .rv)
    (hb0 : ∀ i, b i ≠ 0) :
    residueClass (boxObject (S := S) b hb hb0) (boxObject_isResidue b hb hb0) =
      unitLineClass defSharp he := by
  unfold unitLineClass
  apply residue_class_iso
  have h1 : ∀ i : Fin 1, (1 : RV0 O) ∈ S.carrier .rv := fun _ => one_mem_base
  have h10 : ∀ i : Fin 1, (1 : RV0 O) ≠ 0 := fun _ => WithZero.coe_ne_zero
  refine rvDefinablyEquivalent_of_scale (isRVSet_rvBox b hb) (fun i => 1 / b i)
    (fun i => div_ne_zero (G₀ := RV0 O) (h10 i) (hb0 i))
    (isRVSet_mapGraph_scale b (fun _ => 1) hb h1 h10) (fun t => ?_)
  change t ∈ rvBox O b ↔ (fun i => 1 / b i * t i) ∈ sharp (canonicalStructure (L := J) O hO.out P)
    (signedLabel O hO.out) ({1} : Set (Fin 1 → SignedValueGroup O))
  rw [mem_rvBox_iff hb0]
  constructor
  · intro ht
    refine ⟨fun i => mul_ne_zero (div_ne_zero (G₀ := RV0 O) (h10 i) (hb0 i)) (ht i).1,
      funext fun i => ?_⟩
    change signedLabel O hO.out (1 / b i * t i) = 1
    rw [signedLabel_scale (hb0 i) (h10 i) (ht i).1, (ht i).2, signedLabel_one, one_mul,
      inv_mul_cancel]
  · rintro ⟨ht0, htl⟩ i
    have ht0' : t i ≠ 0 := right_ne_zero_of_mul (ht0 i)
    refine ⟨ht0', ?_⟩
    have h2 : signedLabel O hO.out (1 / b i * t i) = 1 := congrFun htl i
    rw [signedLabel_scale (hb0 i) (h10 i) ht0', signedLabel_one, one_mul] at h2
    exact (inv_mul_eq_one.mp h2).symm

/-- **The class of a box of dimension `k` is the `k`-th power of the unit line.** -/
theorem residueClass_box : ∀ (k : ℕ) (a : Fin k → RV0 O) (ha : ∀ i, a i ∈ S.carrier .rv)
    (ha0 : ∀ i, a i ≠ 0),
    residueClass (boxObject (S := S) a ha ha0) (boxObject_isResidue a ha ha0) =
      unitLineClass defSharp he ^ k
  | 0, a, ha, ha0 => by
    rw [pow_zero]
    apply residue_class_one
    exact ⟨Fin.elim0, Set.eq_singleton_iff_unique_mem.mpr
      ⟨fun i => i.elim0, fun x _ => funext fun i => i.elim0⟩⟩
  | k + 1, a, ha, ha0 => by
    rw [pow_succ, ← residueClass_box k (Fin.init a) (fun i => ha _) (fun i => ha0 _),
      ← residueClass_box_one defSharp he (fun _ => a (Fin.last k)) (fun _ => ha _)
        (fun _ => ha0 _)]
    apply residue_class_product
    have hprod : isRVSet (canonicalStructure (L := J) O hO.out P) S
        (productSet (rvBox O (Fin.init a)) (rvBox O (fun _ : Fin 1 => a (Fin.last k)))) :=
      isRVSet_inter (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
        Sum.inl (isRVSet_rvBox _ fun i => ha _))
        (isRVSet_precomp (M := canonicalStructure (L := J) O hO.out P) (S := S)
        Sum.inr (isRVSet_rvBox _ fun i => ha _))
    have hre := rvDefinablyEquivalent_reindex (S := S)
      (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1)) hprod
    have hset : {y : Fin (k + 1) → RV0 O | y ∘ (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1)) ∈
        productSet (rvBox O (Fin.init a)) (rvBox O (fun _ : Fin 1 => a (Fin.last k)))} =
        rvBox O a := by
      ext y
      simp only [productSet, rvBox, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ j
        obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
        · exact h1 i
        · exact h2 0
      · intro h
        exact ⟨fun i => h (Fin.castSucc i), fun i => by
          have : i = 0 := Subsingleton.elim _ _
          subst this
          exact h (Fin.last k)⟩
    rw [hset] at hre
    exact hre

end Boxes

/-! ### The weight Euler characteristics of an atom -/

section AtomEuler

variable [Field F'] {J JS : Language} [J.Structure K] [J.Structure (Residue O)]
  [JS.Structure (SignedValueGroup O)] {P : F' → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)} {A : Set (SignedValueGroup O)}
  (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (he : A.Definable JS ({1} : Set (Fin 1 → SignedValueGroup O)))
  (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)
  (ordinary : ResidueSemiring (canonicalStructure (L := J) O hO.out P) S (signedLabel O hO.out) →+* ℤ)

omit [Field F'] in
/-- All points of an atom have the weight class `ω Π α`. -/
theorem atomObject_weightAt {k : ℕ} {α : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O))) (ω : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x})
    (x : (atomObject defSharp hα ω hω).carrier) :
    (atomObject defSharp hα ω hω).weightAt x = weightClass O k (ω * ∏ i, α i) := by
  unfold MuGammaRVObject.weightAt
  rw [atomObject_form]
  congr 2
  exact Finset.prod_congr rfl fun i _ => congrFun x.property.2 i

include witness in
omit [Field F'] in
/-- **The Euler characteristic of the points of weight class `t` of an atom** of degree `k` is the
`k`-th power of that of the unit line when `t` is the weight class of the atom, and `0` otherwise. -/
theorem weightEulerObj_atom {k : ℕ} {α : Fin k → SignedValueGroup O}
    (hα : A.Definable JS ({α} : Set (Fin k → SignedValueGroup O))) (ω : SignedValueGroup O)
    (hω : A.Definable JS {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : ({α} : Set (Fin k → SignedValueGroup O)), x.val = Fin.init v ∧
        v (Fin.last k) = (fun _ => ω) x})
    (t : SignedValueGroup O) :
    weightEulerObj T separate witness ordinary t
        (⟨atomObject defSharp hα ω hω, atomObject_isResidue defSharp hα ω hω⟩ :
          (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Obj k) =
      if weightClass O k (ω * ∏ i, α i) = t then ordinary (unitLineClass defSharp he) ^ k
      else 0 := by
  unfold weightEulerObj
  split_ifs with h
  · obtain ⟨a, ⟨ha0, hal⟩, ha⟩ := exists_base_point_sharp defSharp witness hα
    have hset : (atomObject defSharp hα ω hω).weightSet t = rvBox O a := by
      ext x
      rw [mem_rvBox_iff ha0]
      constructor
      · rintro ⟨hx, -⟩ i
        exact ⟨hx.1 i, (congrFun hx.2 i).trans (congrFun hal i).symm⟩
      · intro hx
        have hmem : x ∈ (atomObject defSharp hα ω hω).carrier :=
          ⟨fun i => (hx i).1, funext fun i => (hx i).2.trans (congrFun hal i)⟩
        exact ⟨hmem, (atomObject_weightAt defSharp hα ω hω ⟨x, hmem⟩).trans h⟩
    rw [← map_pow, ← residueClass_box defSharp he k a ha ha0]
    congr 1
    apply residue_class_iso
    change RVDefinablyEquivalent (canonicalStructure (L := J) O hO.out P) S.carrier
      ((atomObject defSharp hα ω hω).weightSet t) (rvBox O a)
    rw [hset]
    exact ⟨Equiv.refl _, definable_identity_label _ S (isRVSet_rvBox a ha)⟩
  · rw [residue_class_zero _ _ ?_, map_zero]
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx, hxt⟩
    exact h ((atomObject_weightAt defSharp hα ω hω ⟨x, hx⟩).symm.trans hxt)

end AtomEuler

end IntegrationTCVF.Section3
