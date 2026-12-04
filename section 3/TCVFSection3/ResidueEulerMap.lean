module

public import TCVFSection3.LambdaRing
public import TCVFSection3.ResidueWeights
public import TCVFSection3.ProductLevels
import all Section4.ResidueScissors
import all Section4.FixedBaseFiberPartition

/-!
# §3.2 · Notation 3.22: the ring homomorphism `φ : K₊ μΓRES[*] → ℤΓ ⊕ X ℤ|Γ|[X]`

For an object `U` of `μΓRES[k]` and a weight class `t` (`weightClass`), let `χ(U_t)` be the Euler
characteristic of the points of `U` of weight class `t` (`weightEulerObj`). Only finitely many
weight classes occur (`MuGammaRVObject.weights`), and they lie over the base
(`MuGammaRVObject.weight_mem_base`). Notation 3.22 sends `U` to `∑_t χ(U_t) p_t` in degree `0` and
to `(∑_t χ(U_t) p_{|t|}) X^k` in degree `k > 0`. With the `ℤΓ`-component the image is an element
of the ring `ℤΓ ⊕ X fn(|Γ|, ℤ)[X]` of §3.2 (`lambdaTarget`), and its coefficients lie in the
subring `ℤ|Γ|` spanned by the points `p_t`.

The weight classes of a product are the products of the weight classes of the factors
(`MuGammaRVObject.weightAt_prod`), so the Euler characteristic of a weight part of a product is a
sum of products of Euler characteristics of weight parts of the factors (`weightEulerObj_prod`).
Hence `φ` is a homomorphism of semirings (`phiHom`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 FirstOrder Set Polynomial

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Weight classes of products -/

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem weightClass_snd (k : ℕ) (γ : SignedValueGroup O) : (weightClass O k γ).2 = γ.2 := by
  unfold weightClass
  split_ifs <;> rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem weightClass_of_eq_zero {k : ℕ} (hk : k = 0) (γ : SignedValueGroup O) :
    weightClass O k γ = γ := by
  subst hk
  exact weightClass_zero γ

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem weightClass_mul (k l : ℕ) (a b : SignedValueGroup O) :
    weightClass O (k + l) (weightClass O k a * weightClass O l b) =
      weightClass O (k + l) (a * b) := by
  rcases Nat.eq_zero_or_pos (k + l) with h | h
  · rw [weightClass_of_eq_zero (by omega : k = 0), weightClass_of_eq_zero (by omega : l = 0)]
  · rw [weightClass_pos h, weightClass_pos h, Prod.snd_mul, Prod.snd_mul, weightClass_snd,
      weightClass_snd]

section Weights

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The weight class of a point of a product is the product of the weight classes of its two
coordinates, taken in the degree of the product. -/
theorem MuGammaRVObject.weightAt_prod {k l : ℕ} (U : MuGammaRVObject M₀ S k)
    (V : MuGammaRVObject M₀ S l) (x : (U.prod V).carrier) :
    (U.prod V).weightAt x = weightClass O (k + l)
      (U.weightAt (RVObject.productLeft U.toRVObject V.toRVObject x) *
        V.weightAt (RVObject.productRight U.toRVObject V.toRVObject x)) := by
  simp only [MuGammaRVObject.weightAt]
  rw [weightClass_mul]
  congr 1
  change U.form _ * V.form _ *
      ∏ i : Fin (k + l), signedLabel O hO.out (RVObject.productLabel U.toRVObject V.toRVObject x i) = _
  rw [Fin.prod_univ_add]
  simp only [RVObject.productLabel, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr]
  exact mul_mul_mul_comm _ _ _ _

variable (T : RVValueSection O)
  (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D →
    SeparatedSets (fun _ => True) (fun _ => True)
      {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
  (witness : ∀ {n} (D : Set (Fin n → RV0 O)),
    isRVSet (canonicalStructure (L := J) O hO.out P) S D → D.Nonempty →
    ∃ x ∈ D, ∀ i, x i ∈ S.carrier .rv)

include separate witness in
/-- A residue object has only finitely many weight classes. -/
theorem MuGammaRVObject.finite_range_weightAt {k : ℕ} (W : MuGammaRVObject M₀ S k)
    (hW : W.IsResidue) : (Set.range W.weightAt).Finite := by
  classical
  obtain ⟨n, Q, -, -, hcover, hconst⟩ := exists_formLabel_partition T separate witness W hW
  let pick (i : Fin n) : SignedValueGroup O :=
    if h : ∃ x : W.carrier, x.val ∈ Q i then W.weightAt h.choose else 1
  refine (Set.finite_range pick).subset ?_
  rintro _ ⟨x, rfl⟩
  have hx : x.val ∈ ⋃ i, Q i := by
    rw [hcover]
    exact x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have h : ∃ x : W.carrier, x.val ∈ Q i := ⟨x, hi⟩
  refine ⟨i, ?_⟩
  change (if h : ∃ x : W.carrier, x.val ∈ Q i then W.weightAt h.choose else 1) = _
  rw [dite_pos_eq h]
  obtain ⟨hf, hl⟩ := hconst i h.choose x h.choose_spec hi
  simp only [MuGammaRVObject.weightAt]
  rw [hf]
  congr 2
  exact Finset.prod_congr rfl fun j _ => congrFun hl j

/-- The weight classes of the points of a residue object. -/
@[expose]
def MuGammaRVObject.weights {k : ℕ} (W : MuGammaRVObject M₀ S k) (hW : W.IsResidue) :
    Finset (SignedValueGroup O) :=
  (W.finite_range_weightAt T separate witness hW).toFinset

theorem MuGammaRVObject.mem_weights {k : ℕ} (W : MuGammaRVObject M₀ S k) (hW : W.IsResidue)
    (t : SignedValueGroup O) :
    t ∈ W.weights T separate witness hW ↔ ∃ x, W.weightAt x = t := by
  unfold MuGammaRVObject.weights
  rw [Set.Finite.mem_toFinset]
  rfl

theorem MuGammaRVObject.weightAt_mem_weights {k : ℕ} (W : MuGammaRVObject M₀ S k)
    (hW : W.IsResidue) (x : W.carrier) : W.weightAt x ∈ W.weights T separate witness hW :=
  (W.mem_weights T separate witness hW _).mpr ⟨x, rfl⟩

include separate witness in
/-- **The weight classes lie over the base**: the volume form and the signed values of the label
are constant on the pieces of a definable partition, and each piece has a point over the base. -/
theorem MuGammaRVObject.weight_mem_base {G : AddSubgroup (Additive O.ValueGroupˣ)}
    (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ G)
    {k : ℕ} (W : MuGammaRVObject M₀ S k) (hW : W.IsResidue) (x : W.carrier) :
    Additive.ofMul (W.weightAt x).2 ∈ G := by
  classical
  obtain ⟨n, Q, hQ, -, hcover, hconst⟩ := exists_formLabel_partition T separate witness W hW
  have hx : x.val ∈ ⋃ i, Q i := by
    rw [hcover]
    exact x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  let c : Fin (k + 1) → SignedValueGroup O :=
    Fin.cons (W.form x) fun j => signedLabel O hO.out (W.label x j)
  choose r hr0 hrc using fun j => signedLabel_rep O hO.out (c j)
  let D : Set (Fin W.arity ⊕ Fin (k + 1) → RV0 O) :=
    mixedValuePullback O hO.out (formLabelSet W) ∩ {w | w ∘ Sum.inl ∈ Q i}
  have hD : isRVSet M₀ S D :=
    isRVSet_inter (isRVSet_formLabelSet W) (isRVSet_precomp Sum.inl (hQ i))
  have hD' := isRVSet_precomp (M := M₀) (S := S)
    (finSumFinEquiv : Fin W.arity ⊕ Fin (k + 1) ≃ Fin (W.arity + (k + 1))) hD
  have hne : {y : Fin (W.arity + (k + 1)) → RV0 O | y ∘ finSumFinEquiv ∈ D}.Nonempty := by
    refine ⟨Sum.elim x.val r ∘ finSumFinEquiv.symm, ?_⟩
    change (Sum.elim x.val r ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∈ D
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    refine ⟨⟨fun j => hr0 j, ?_⟩, hi⟩
    refine ⟨x.property, ?_⟩
    funext j
    exact hrc j
  obtain ⟨y, hy, hyS⟩ := witness _ hD' hne
  have hy' : (∀ j, y (finSumFinEquiv (Sum.inr j)) ≠ 0) ∧
      ((y ∘ finSumFinEquiv) ∘ Sum.inl, signedLabel O hO.out ∘ ((y ∘ finSumFinEquiv) ∘ Sum.inr)) ∈
        formLabelSet W := hy.1
  obtain ⟨-, hmem, heq⟩ := hy'
  have hyQ : (y ∘ finSumFinEquiv) ∘ Sum.inl ∈ Q i := hy.2
  obtain ⟨hf, hl⟩ := hconst i ⟨_, hmem⟩ x hyQ hi
  have hval (j : Fin (k + 1)) :
      Additive.ofMul (signedLabel O hO.out (y (finSumFinEquiv (Sum.inr j)))).2 ∈ G := by
    rw [← valueCoordinate_eq_signedLabel O hO.out]
    exact base ⟨_, hyS _⟩
  have hform : W.form x = signedLabel O hO.out (y (finSumFinEquiv (Sum.inr 0))) := by
    have h0 := congrFun heq 0
    simp only [Function.comp_apply, Fin.cons_zero] at h0
    rw [← hf]
    exact h0.symm
  have hlab (j : Fin k) : signedLabel O hO.out (W.label x j) =
      signedLabel O hO.out (y (finSumFinEquiv (Sum.inr j.succ))) := by
    have h1 := congrFun heq j.succ
    simp only [Function.comp_apply, Fin.cons_succ] at h1
    rw [← congrFun hl j]
    exact h1.symm
  simp only [MuGammaRVObject.weightAt]
  rw [weightClass_snd, Prod.snd_mul, Prod.snd_prod, ofMul_mul, ofMul_prod]
  refine G.add_mem ?_ (G.sum_mem fun j _ => ?_)
  · rw [hform]
    exact hval 0
  · rw [hlab]
    exact hval _

end Weights

/-! ### Weighted sums -/

section Sums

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

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The Euler characteristic of a weight class that does not occur is `0`. -/
theorem weightEulerObj_eq_zero {k : ℕ} (U : (muGammaRES M₀ S).Obj k) (t : SignedValueGroup O)
    (ht : ∀ x, U.1.weightAt x ≠ t) : weightEulerObj T separate witness ordinary t U = 0 := by
  unfold weightEulerObj
  rw [residue_class_zero _ _ (Set.eq_empty_of_forall_notMem fun u hu => by
    obtain ⟨h, hu⟩ := hu
    exact ht ⟨u, h⟩ hu), map_zero]

/-- `∑_t χ(U_t) f(t)`, the sum over the weight classes of a residue object. -/
@[expose]
def weightSum {M : Type*} [AddCommGroup M] {k : ℕ} (U : (muGammaRES M₀ S).Obj k)
    (f : SignedValueGroup O → M) : M :=
  ∑ t ∈ U.1.weights T separate witness U.2, weightEulerObj T separate witness ordinary t U • f t

/-- The weighted sum may be taken over any finite set containing the weight classes. -/
theorem weightSum_eq {M : Type*} [AddCommGroup M] {k : ℕ} (U : (muGammaRES M₀ S).Obj k)
    (f : SignedValueGroup O → M) (s : Finset (SignedValueGroup O)) (hs : ∀ x, U.1.weightAt x ∈ s) :
    weightSum T separate witness ordinary U f =
      ∑ t ∈ s, weightEulerObj T separate witness ordinary t U • f t := by
  unfold weightSum
  refine Finset.sum_subset (fun t ht => ?_) fun t _ ht => ?_
  · obtain ⟨x, rfl⟩ := (U.1.mem_weights T separate witness U.2 t).mp ht
    exact hs x
  · rw [weightEulerObj_eq_zero T separate witness ordinary U t fun x hx =>
      ht ((U.1.mem_weights T separate witness U.2 t).mpr ⟨x, hx⟩), zero_smul]

theorem weightSum_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] {k : ℕ}
    (U : (muGammaRES M₀ S).Obj k) (f : SignedValueGroup O → M) (g : M →+ N) :
    g (weightSum T separate witness ordinary U f) =
      weightSum T separate witness ordinary U (g ∘ f) := by
  unfold weightSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => map_zsmul g _ _

theorem weightSum_iso {M : Type*} [AddCommGroup M] {k : ℕ} {U V : (muGammaRES M₀ S).Obj k}
    (h : (muGammaRES M₀ S).Iso U V) (f : SignedValueGroup O → M) :
    weightSum T separate witness ordinary U f = weightSum T separate witness ordinary V f := by
  classical
  let s := U.1.weights T separate witness U.2 ∪ V.1.weights T separate witness V.2
  rw [weightSum_eq T separate witness ordinary U f s fun x =>
      Finset.mem_union_left _ (U.1.weightAt_mem_weights T separate witness U.2 x),
    weightSum_eq T separate witness ordinary V f s fun x =>
      Finset.mem_union_right _ (V.1.weightAt_mem_weights T separate witness V.2 x)]
  exact Finset.sum_congr rfl fun t _ => by
    rw [weightEulerObj_iso T separate witness ordinary t h]

theorem weightSum_empty {M : Type*} [AddCommGroup M] {k : ℕ} {U : (muGammaRES M₀ S).Obj k}
    (h : (muGammaRES M₀ S).IsEmpty U) (f : SignedValueGroup O → M) :
    weightSum T separate witness ordinary U f = 0 := by
  rw [weightSum_eq T separate witness ordinary U f ∅ fun x => by
    change U.1.carrier = ∅ at h
    exact ((Set.eq_empty_iff_forall_notMem.mp h) _ x.property).elim]
  exact Finset.sum_empty

theorem weightSum_cut {M : Type*} [AddCommGroup M] {k : ℕ} {U V W : (muGammaRES M₀ S).Obj k}
    (h : (muGammaRES M₀ S).IsCut U V W) (f : SignedValueGroup O → M) :
    weightSum T separate witness ordinary U f =
      weightSum T separate witness ordinary V f + weightSum T separate witness ordinary W f := by
  classical
  let s := U.1.weights T separate witness U.2 ∪ V.1.weights T separate witness V.2 ∪
    W.1.weights T separate witness W.2
  rw [weightSum_eq T separate witness ordinary U f s fun x => Finset.mem_union_left _
      (Finset.mem_union_left _ (U.1.weightAt_mem_weights T separate witness U.2 x)),
    weightSum_eq T separate witness ordinary V f s fun x => Finset.mem_union_left _
      (Finset.mem_union_right _ (V.1.weightAt_mem_weights T separate witness V.2 x)),
    weightSum_eq T separate witness ordinary W f s fun x =>
      Finset.mem_union_right _ (W.1.weightAt_mem_weights T separate witness W.2 x),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by
    rw [weightEulerObj_cut T separate witness ordinary t h, add_smul]

/-- The weighted sum of the unit object is `f(1)`. -/
theorem weightSum_unit {M : Type*} [AddCommGroup M] {U : (muGammaRES M₀ S).Obj 0}
    (h : (muGammaRES M₀ S).IsUnit U) (f : SignedValueGroup O → M) :
    weightSum T separate witness ordinary U f = f 1 := by
  obtain ⟨x, hx, h1⟩ := h
  have hw (y : U.1.carrier) : U.1.weightAt y = 1 := by
    simp only [MuGammaRVObject.weightAt, weightClass_zero, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
    exact h1 y
  rw [weightSum_eq T separate witness ordinary U f {1} fun y => Finset.mem_singleton.mpr (hw y),
    Finset.sum_singleton]
  have hset : (U.1.weightPart T separate witness U.2 1).toRVObject.carrier = {x} := by
    change U.1.weightSet 1 = {x}
    rw [← hx]
    ext u
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, hw ⟨u, h⟩⟩⟩
  unfold weightEulerObj
  rw [residue_class_one (U.1.weightPart T separate witness U.2 1).toRVObject
    (U.1.weightPart_isResidue T separate witness U.2 1) ⟨x, hset⟩, map_one, one_smul]

/-- **The Euler characteristics of the weight parts of a product.** -/
theorem weightEulerObj_prod {k l : ℕ} (U : (muGammaRES M₀ S).Obj k)
    (V : (muGammaRES M₀ S).Obj l) (s : SignedValueGroup O) (A B : Finset (SignedValueGroup O))
    (hA : ∀ x, U.1.weightAt x ∈ A) (hB : ∀ y, V.1.weightAt y ∈ B) :
    weightEulerObj T separate witness ordinary s
        (⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩ : (muGammaRES M₀ S).Obj (k + l)) =
      ∑ p ∈ A ×ˢ B, if weightClass O (k + l) (p.1 * p.2) = s then
        weightEulerObj T separate witness ordinary p.1 U *
          weightEulerObj T separate witness ordinary p.2 V else 0 := by
  classical
  have hW : (U.1.prod V.1).IsResidue := MuGammaRVObject.prod_isResidue U.2 V.2
  let e := (finSumFinEquiv : Fin U.1.arity ⊕ Fin V.1.arity ≃ Fin (U.1.arity + V.1.arity))
  let q : Fin (A ×ˢ B).card ≃ ↥(A ×ˢ B) := (A ×ˢ B).equivFin.symm
  let piece (i : Fin (A ×ˢ B).card) : Set (Fin (U.1.arity + V.1.arity) → RV0 O) :=
    (U.1.prod V.1).weightSet s ∩
      {x | x ∘ e ∘ Sum.inl ∈ U.1.weightSet (q i).1.1 ∧ x ∘ e ∘ Sum.inr ∈ V.1.weightSet (q i).1.2}
  have hmem (i : Fin (A ×ˢ B).card) (x : Fin (U.1.arity + V.1.arity) → RV0 O) :
      x ∈ piece i ↔ x ∈ (U.1.prod V.1).weightSet s ∧
        (x ∘ e ∘ Sum.inl ∈ U.1.weightSet (q i).1.1 ∧
          x ∘ e ∘ Sum.inr ∈ V.1.weightSet (q i).1.2) := Iff.rfl
  have hpiece (i : Fin (A ×ˢ B).card) : isRVSet M₀ S (piece i) :=
    isRVSet_inter ((U.1.prod V.1).isRVSet_weightSet T separate witness hW s)
      (isRVSet_inter
        (isRVSet_precomp (e ∘ Sum.inl) (U.1.isRVSet_weightSet T separate witness U.2 (q i).1.1))
        (isRVSet_precomp (e ∘ Sum.inr) (V.1.isRVSet_weightSet T separate witness V.2 (q i).1.2)))
  have hdisj : Pairwise fun i j => Disjoint (piece i) (piece j) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij (q.injective (Subtype.ext (Prod.ext ?_ ?_)))
    · obtain ⟨_, ⟨_, e1⟩, _⟩ := (hmem i x).mp hi
      obtain ⟨_, ⟨_, e2⟩, _⟩ := (hmem j x).mp hj
      exact e1.symm.trans e2
    · obtain ⟨_, _, ⟨_, e1⟩⟩ := (hmem i x).mp hi
      obtain ⟨_, _, ⟨_, e2⟩⟩ := (hmem j x).mp hj
      exact e1.symm.trans e2
  have hcover : ⋃ i, piece i =
      ((U.1.prod V.1).weightPart T separate witness hW s).toRVObject.carrier := by
    change ⋃ i, piece i = (U.1.prod V.1).weightSet s
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ((hmem i x).mp hi).1
    · intro hx
      have hxW : x ∈ (U.1.prod V.1).carrier := hx.1
      let p : ↥(A ×ˢ B) := ⟨(U.1.weightAt ⟨_, hxW.1⟩, V.1.weightAt ⟨_, hxW.2⟩),
        Finset.mem_product.mpr ⟨hA _, hB _⟩⟩
      refine ⟨q.symm p, (hmem _ x).mpr ⟨hx, ?_, ?_⟩⟩
      · rw [Equiv.apply_symm_apply]
        exact ⟨hxW.1, rfl⟩
      · rw [Equiv.apply_symm_apply]
        exact ⟨hxW.2, rfl⟩
  have key := residue_class_partition
    ((U.1.prod V.1).weightPart T separate witness hW s).toRVObject
    ((U.1.prod V.1).weightPart_isResidue T separate witness hW s) piece hpiece hdisj hcover
  unfold weightEulerObj
  change ordinary (residueClass ((U.1.prod V.1).weightPart T separate witness hW s).toRVObject
    ((U.1.prod V.1).weightPart_isResidue T separate witness hW s)) = _
  rw [key, map_sum, ← Finset.sum_coe_sort (A ×ˢ B)]
  refine Fintype.sum_equiv q _ _ fun i => ?_
  by_cases hp : weightClass O (k + l) ((q i).1.1 * (q i).1.2) = s
  · rw [ite_pos_eq hp, ← map_mul]
    congr 1
    refine residue_class_product _ _ _ _ _ _ ?_
    have h := rv_reindex_equivalent M₀ S e.symm _
      (rv_product_definable (U.1.isRVSet_weightSet T separate witness U.2 (q i).1.1)
        (V.1.isRVSet_weightSet T separate witness V.2 (q i).1.2))
    rw [Equiv.symm_symm] at h
    change RVDefinablyEquivalent M₀ S.carrier
      (productSet (U.1.weightSet (q i).1.1) (V.1.weightSet (q i).1.2)) (piece i)
    have hset : piece i = {y | y ∘ e ∈ productSet (U.1.weightSet (q i).1.1)
        (V.1.weightSet (q i).1.2)} := by
      ext x
      rw [hmem]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨⟨U.1.weightSet_subset _ h1, V.1.weightSet_subset _ h2⟩, ?_⟩, h1, h2⟩
        rw [MuGammaRVObject.weightAt_prod]
        obtain ⟨_, e1⟩ := h1
        obtain ⟨_, e2⟩ := h2
        rw [← hp]
        exact congrArg₂ (fun a b => weightClass O (k + l) (a * b)) e1 e2
    rw [hset]
    exact h
  · rw [ite_neg_eq hp]
    refine (congrArg ordinary (residue_class_zero _ _ ?_)).trans (map_zero ordinary)
    change piece i = ∅
    refine Set.eq_empty_of_forall_notMem fun x hx => hp ?_
    obtain ⟨⟨hxW, hs⟩, ⟨_, e1⟩, ⟨_, e2⟩⟩ := (hmem i x).mp hx
    rw [← hs, MuGammaRVObject.weightAt_prod]
    exact (congrArg₂ (fun a b => weightClass O (k + l) (a * b)) e1 e2).symm

/-- **The weighted sum of a product** is the product of the weighted sums, when `f` is
multiplicative on the weight classes. -/
theorem weightSum_prod {R : Type*} [CommRing R] {k l : ℕ} (U : (muGammaRES M₀ S).Obj k)
    (V : (muGammaRES M₀ S).Obj l) (f : SignedValueGroup O → R)
    (hf : ∀ a ∈ U.1.weights T separate witness U.2, ∀ b ∈ V.1.weights T separate witness V.2,
      f (weightClass O (k + l) (a * b)) = f a * f b) :
    weightSum T separate witness ordinary
        (⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩ : (muGammaRES M₀ S).Obj (k + l)) f =
      weightSum T separate witness ordinary U f * weightSum T separate witness ordinary V f := by
  classical
  let A := U.1.weights T separate witness U.2
  let B := V.1.weights T separate witness V.2
  let c : SignedValueGroup O × SignedValueGroup O → SignedValueGroup O :=
    fun p => weightClass O (k + l) (p.1 * p.2)
  let C := (A ×ˢ B).image c
  have hC (x : (U.1.prod V.1).carrier) : (U.1.prod V.1).weightAt x ∈ C := by
    rw [MuGammaRVObject.weightAt_prod]
    have hp : (U.1.weightAt (RVObject.productLeft U.1.toRVObject V.1.toRVObject x),
        V.1.weightAt (RVObject.productRight U.1.toRVObject V.1.toRVObject x)) ∈ A ×ˢ B :=
      Finset.mem_product.mpr ⟨U.1.weightAt_mem_weights T separate witness U.2 _,
        V.1.weightAt_mem_weights T separate witness V.2 _⟩
    exact Finset.mem_image_of_mem c hp
  rw [weightSum_eq T separate witness ordinary _ f C hC]
  simp_rw [weightEulerObj_prod T separate witness ordinary U V _ A B
    (U.1.weightAt_mem_weights T separate witness U.2)
    (V.1.weightAt_mem_weights T separate witness V.2), Finset.sum_smul]
  rw [Finset.sum_comm]
  have hrhs : weightSum T separate witness ordinary U f * weightSum T separate witness ordinary V f =
      ∑ p ∈ A ×ˢ B, (weightEulerObj T separate witness ordinary p.1 U *
        weightEulerObj T separate witness ordinary p.2 V) • f (c p) := by
    unfold weightSum
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    change _ = _ • f (weightClass O (k + l) (a * b))
    rw [hf a ha b hb, smul_mul_smul_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp_rw [ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  exact ite_pos_eq (Finset.mem_image_of_mem c hp)

end Sums

/-! ### The homomorphism `φ` -/

section Phi

variable {F : Type*} [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG : Language} [JG.Structure O.ValueGroupˣ] {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

/-- The point `p_{|t|}` of `fn(|Γ|, ℤ)`, `0` off the base. -/
@[expose]
def absPoint (t : SignedValueGroup O) : EulerFn χ hV := by
  classical
  exact if h : Additive.ofMul t.2 ∈ Gm then
    EulerFn.pt (Additive.ofMul t.2) (show Additive.ofMul t.2 ∈ Gm.toAddSubgroup from h) else 0

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem absPoint_of_mem {t : SignedValueGroup O} (h : Additive.ofMul t.2 ∈ Gm) :
    absPoint χ hV t =
      EulerFn.pt (Additive.ofMul t.2) (show Additive.ofMul t.2 ∈ Gm.toAddSubgroup from h) := by
  classical
  unfold absPoint
  rw [dite_pos_eq h]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem absPoint_weightClass (k : ℕ) (t : SignedValueGroup O) :
    absPoint χ hV (weightClass O k t) = absPoint χ hV t := by
  classical
  by_cases h : Additive.ofMul t.2 ∈ Gm
  · have h' : Additive.ofMul (weightClass O k t).2 ∈ Gm := by rwa [weightClass_snd]
    rw [absPoint_of_mem χ hV h, absPoint_of_mem χ hV h']
    ext u
    rw [EulerFn.pt_toFun, EulerFn.pt_toFun, weightClass_snd]
  · have h' : Additive.ofMul (weightClass O k t).2 ∉ Gm := by rwa [weightClass_snd]
    unfold absPoint
    rw [dite_neg_eq h, dite_neg_eq h']

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem absPoint_mul {a b : SignedValueGroup O} (ha : Additive.ofMul a.2 ∈ Gm)
    (hb : Additive.ofMul b.2 ∈ Gm) :
    absPoint χ hV (a * b) = absPoint χ hV a * absPoint χ hV b := by
  have hab : Additive.ofMul (a * b).2 ∈ Gm := by
    rw [Prod.snd_mul, ofMul_mul]
    exact Gm.add_mem ha hb
  rw [absPoint_of_mem χ hV hab, absPoint_of_mem χ hV ha, absPoint_of_mem χ hV hb,
    EulerFn.pt_mul_pt]
  congr 1

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem absPoint_one : absPoint χ hV (1 : SignedValueGroup O) = 1 := by
  rw [absPoint_of_mem χ hV (show Additive.ofMul (1 : SignedValueGroup O).2 ∈ Gm from Gm.zero_mem)]
  ext t
  rw [EulerFn.pt_toFun, EulerFn.one_toFun]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] hO [LinearOrder F] in
theorem iotaHom_pointVal (t : SignedValueGroup O) :
    iotaHom χ hV (pointVal Gm t) = absPoint χ hV t := by
  classical
  by_cases h : Additive.ofMul t.2 ∈ Gm
  · rw [pointVal_of_mem h, iotaHom_single, absPoint_of_mem χ hV h]
  · unfold pointVal absPoint
    rw [dite_neg_eq h, dite_neg_eq h, map_zero]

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
  (base : ∀ t : S.carrier .rv, Additive.ofMul (RVValueSection.valueCoordinate t.val) ∈ Gm)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- Notation 3.22 in degree `0`: `∑_t χ(U_t) p_t ∈ ℤΓ`, and `0` in positive degree. -/
@[expose]
def phiDeg0 {k : ℕ} (U : (muGammaRES M₀ S).Obj k) : MonoidAlgebra ℤ (baseSignedGroup F Gm) := by
  classical
  exact if k = 0 then weightSum T separate witness ordinary U (pointVal Gm) else 0

/-- Notation 3.22: the coefficient `∑_t χ(U_t) p_{|t|}` of `X^k`. -/
@[expose]
def phiFn {k : ℕ} (U : (muGammaRES M₀ S).Obj k) : EulerFn χ hV :=
  weightSum T separate witness ordinary U (absPoint χ hV)

omit [LinearOrder F] in
theorem iota_phiDeg0 {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    iotaHom χ hV (phiDeg0 T separate witness ordinary U) =
      (monomial k (phiFn χ hV T separate witness ordinary U)).coeff 0 := by
  classical
  rw [Polynomial.coeff_monomial]
  unfold phiDeg0
  by_cases hk : k = 0
  · rw [ite_pos_eq hk, ite_pos_eq hk]
    change (iotaHom χ hV).toAddMonoidHom (weightSum T separate witness ordinary U (pointVal Gm)) = _
    rw [weightSum_map]
    unfold phiFn
    congr 1
    funext t
    exact iotaHom_pointVal χ hV t
  · rw [ite_neg_eq hk, ite_neg_eq hk, map_zero]

/-- The image `(φ⁰_U, φ_U X^k)` of an object of `μΓRES[k]`. -/
@[expose]
def phiVal {k : ℕ} (U : (muGammaRES M₀ S).Obj k) : lambdaTarget χ hV :=
  ⟨(phiDeg0 T separate witness ordinary U, monomial k (phiFn χ hV T separate witness ordinary U)),
    iota_phiDeg0 χ hV T separate witness ordinary U⟩

include base in
omit [LinearOrder F] in
theorem phiVal_prod {k l : ℕ} (U : (muGammaRES M₀ S).Obj k) (V : (muGammaRES M₀ S).Obj l) :
    phiVal χ hV T separate witness ordinary
        (⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩ : (muGammaRES M₀ S).Obj (k + l)) =
      phiVal χ hV T separate witness ordinary U * phiVal χ hV T separate witness ordinary V := by
  classical
  have hbase {m : ℕ} (W : (muGammaRES M₀ S).Obj m) (a : SignedValueGroup O)
      (ha : a ∈ W.1.weights T separate witness W.2) : Additive.ofMul a.2 ∈ Gm := by
    obtain ⟨x, rfl⟩ := (W.1.mem_weights T separate witness W.2 a).mp ha
    exact W.1.weight_mem_base T separate witness (G := Gm.toAddSubgroup) base W.2 x
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change phiDeg0 T separate witness ordinary
        (⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩ : (muGammaRES M₀ S).Obj (k + l)) =
      phiDeg0 T separate witness ordinary U * phiDeg0 T separate witness ordinary V
    unfold phiDeg0
    by_cases hk : k = 0
    · by_cases hl : l = 0
      · rw [ite_pos_eq (by omega : k + l = 0), ite_pos_eq hk, ite_pos_eq hl]
        refine weightSum_prod T separate witness ordinary U V _ fun a ha b hb => ?_
        rw [weightClass_of_eq_zero (by omega : k + l = 0)]
        exact pointVal_mul (hbase U a ha) (hbase V b hb)
      · rw [ite_neg_eq (by omega : ¬ k + l = 0), ite_neg_eq hl, mul_zero]
    · rw [ite_neg_eq (by omega : ¬ k + l = 0), ite_neg_eq hk, zero_mul]
  · change monomial (k + l) (phiFn χ hV T separate witness ordinary
        (⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩ : (muGammaRES M₀ S).Obj (k + l))) =
      monomial k (phiFn χ hV T separate witness ordinary U) *
        monomial l (phiFn χ hV T separate witness ordinary V)
    rw [Polynomial.monomial_mul_monomial]
    congr 1
    refine weightSum_prod T separate witness ordinary U V _ fun a ha b hb => ?_
    rw [absPoint_weightClass, absPoint_mul χ hV (hbase U a ha) (hbase V b hb)]

omit [LinearOrder F] in
theorem phiVal_iso {k : ℕ} {U V : (muGammaRES M₀ S).Obj k} (h : (muGammaRES M₀ S).Iso U V) :
    phiVal χ hV T separate witness ordinary U = phiVal χ hV T separate witness ordinary V := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change phiDeg0 T separate witness ordinary U = phiDeg0 T separate witness ordinary V
    unfold phiDeg0
    rw [weightSum_iso T separate witness ordinary h]
  · change monomial k (phiFn χ hV T separate witness ordinary U) =
      monomial k (phiFn χ hV T separate witness ordinary V)
    unfold phiFn
    rw [weightSum_iso T separate witness ordinary h]

omit [LinearOrder F] in
theorem phiVal_empty {k : ℕ} {U : (muGammaRES M₀ S).Obj k} (h : (muGammaRES M₀ S).IsEmpty U) :
    phiVal χ hV T separate witness ordinary U = 0 := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change phiDeg0 T separate witness ordinary U = 0
    unfold phiDeg0
    rw [weightSum_empty T separate witness ordinary h, ite_self]
  · change monomial k (phiFn χ hV T separate witness ordinary U) = 0
    unfold phiFn
    rw [weightSum_empty T separate witness ordinary h, map_zero]

omit [LinearOrder F] in
theorem phiVal_unit {U : (muGammaRES M₀ S).Obj 0} (h : (muGammaRES M₀ S).IsUnit U) :
    phiVal χ hV T separate witness ordinary U = 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change phiDeg0 T separate witness ordinary U = 1
    unfold phiDeg0
    rw [ite_pos_eq rfl, weightSum_unit T separate witness ordinary h, pointVal_one]
  · change monomial 0 (phiFn χ hV T separate witness ordinary U) = 1
    unfold phiFn
    rw [weightSum_unit T separate witness ordinary h, absPoint_one,
      Polynomial.monomial_zero_left, map_one]

omit [LinearOrder F] in
theorem phiVal_cut {k : ℕ} {U V W : (muGammaRES M₀ S).Obj k}
    (h : (muGammaRES M₀ S).IsCut U V W) :
    phiVal χ hV T separate witness ordinary U =
      phiVal χ hV T separate witness ordinary V + phiVal χ hV T separate witness ordinary W := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change phiDeg0 T separate witness ordinary U =
      phiDeg0 T separate witness ordinary V + phiDeg0 T separate witness ordinary W
    unfold phiDeg0
    split_ifs
    · exact weightSum_cut T separate witness ordinary h _
    · rw [add_zero]
  · change monomial k (phiFn χ hV T separate witness ordinary U) =
      monomial k (phiFn χ hV T separate witness ordinary V) +
        monomial k (phiFn χ hV T separate witness ordinary W)
    unfold phiFn
    rw [weightSum_cut T separate witness ordinary h, map_add]

include base in
omit [LinearOrder F] in
theorem phiVal_isProduct {k l : ℕ} {U : (muGammaRES M₀ S).Obj k} {V : (muGammaRES M₀ S).Obj l}
    {W : (muGammaRES M₀ S).Obj (k + l)} (h : (muGammaRES M₀ S).IsProduct U V W) :
    phiVal χ hV T separate witness ordinary W =
      phiVal χ hV T separate witness ordinary U * phiVal χ hV T separate witness ordinary V := by
  have hiso : (muGammaRES M₀ S).Iso
      (⟨U.1.prod V.1, MuGammaRVObject.prod_isResidue U.2 V.2⟩ : (muGammaRES M₀ S).Obj (k + l)) W :=
    h
  rw [← phiVal_prod χ hV T separate witness ordinary base U V]
  exact (phiVal_iso χ hV T separate witness ordinary hiso).symm

include base in
/-- **Notation 3.22: the ring homomorphism `φ : K₊ μΓRES[*] → ℤΓ ⊕ X fn(|Γ|, ℤ)[X]`**,
`[U] ↦ φ_{[U]} X^k`, with `φ_U = ∑_t χ(U_t) p_t` in degree `0` and `∑_t χ(U_t) p_{|t|}` in
degree `k > 0`. -/
@[expose]
def phiHom : (muGammaRES M₀ S).Semiring →+* lambdaTarget χ hV :=
  (muGammaRES M₀ S).semiringLift (fun U => phiVal χ hV T separate witness ordinary U)
    (phiVal_iso χ hV T separate witness ordinary) (phiVal_empty χ hV T separate witness ordinary)
    (phiVal_unit χ hV T separate witness ordinary) (phiVal_cut χ hV T separate witness ordinary)
    (phiVal_isProduct χ hV T separate witness ordinary base)

include base in
omit [LinearOrder F] in
theorem phiHom_cls {k : ℕ} (U : (muGammaRES M₀ S).Obj k) :
    phiHom χ hV T separate witness ordinary base ((muGammaRES M₀ S).cls U) =
      phiVal χ hV T separate witness ordinary U :=
  GradedScissors.semiringLift_cls (muGammaRES M₀ S) _ (phiVal_iso χ hV T separate witness ordinary)
    (phiVal_empty χ hV T separate witness ordinary) (phiVal_unit χ hV T separate witness ordinary)
    (phiVal_cut χ hV T separate witness ordinary)
    (phiVal_isProduct χ hV T separate witness ordinary base) U

end Phi

end IntegrationTCVF.Section3
