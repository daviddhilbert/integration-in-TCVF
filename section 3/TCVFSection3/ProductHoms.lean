module

public import TCVFSection3.Restriction
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Products of isomorphisms of `μΓRV`

Isomorphisms `F : U → U'` and `G : V → V'` of `μΓRV` give an isomorphism `F × G : U × V → U' × V'`
of the products (`MuGammaRVObject.isomorphic_prod`). The local function of `(F × G)†` at a point is
the product of those of `F†` and `G†`, its normalized partial derivatives form a block-diagonal
matrix, and the Jacobians and volume forms multiply. The exceptional set is the preimage under
the product label of `f(B) × RV^l ∪ RV^k × g(B')`, which has `RV`-dimension less than `k + l`
because `f(B)` and `g(B')` have empty interiors.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Concatenating tuples -/

section Combine

variable {α : Type*} {m n : ℕ}

/-- The tuple `(a, b)`. -/
@[expose]
def combine (a : Fin m → α) (b : Fin n → α) : Fin (m + n) → α :=
  Sum.elim a b ∘ finSumFinEquiv.symm

@[simp]
theorem combine_castAdd (a : Fin m → α) (b : Fin n → α) (i : Fin m) :
    combine a b (Fin.castAdd n i) = a i := by
  simp [combine]

@[simp]
theorem combine_natAdd (a : Fin m → α) (b : Fin n → α) (j : Fin n) :
    combine a b (Fin.natAdd m j) = b j := by
  simp [combine]

@[simp]
theorem combine_comp_inl (a : Fin m → α) (b : Fin n → α) :
    combine a b ∘ finSumFinEquiv ∘ Sum.inl = a := by
  funext i
  simp [combine]

@[simp]
theorem combine_comp_inr (a : Fin m → α) (b : Fin n → α) :
    combine a b ∘ finSumFinEquiv ∘ Sum.inr = b := by
  funext i
  simp [combine]

theorem combine_split (w : Fin (m + n) → α) :
    combine (w ∘ finSumFinEquiv ∘ Sum.inl) (w ∘ finSumFinEquiv ∘ Sum.inr) = w := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [combine]

theorem continuous_combine_left [TopologicalSpace α] (b : Fin n → α) :
    Continuous fun a : Fin m → α => combine a b := by
  refine continuous_pi fun i => ?_
  simp only [combine, Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl j => exact continuous_apply j
  | inr j => exact continuous_const

theorem continuous_combine_right [TopologicalSpace α] (a : Fin m → α) :
    Continuous fun b : Fin n → α => combine a b := by
  refine continuous_pi fun i => ?_
  simp only [combine, Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl j => exact continuous_const
  | inr j => exact continuous_apply j

end Combine

/-! ### Interiors and dimensions -/

section Dimension

/-- A set in `RV^k` of `RV`-dimension less than `k` has empty interior. -/
theorem interior_eq_empty_of_rvDimLT {k : ℕ} {X : Set (Fin k → RV0 O)} (h : RVDimLT O X k) :
    interior X = ∅ := by
  by_contra hne
  have hne' : (interior X).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hint : HasInteriorProjection (k := k) X :=
    ⟨Function.Embedding.refl _, by
      convert hne' using 2
      ext x
      simp only [coordinateProjection, mem_image]
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩⟩
  have hX : X.Nonempty := hne'.mono interior_subset
  have := le_projectionDimension hint
  unfold RVDimLT at h
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hX] at h
  exact absurd (WithBot.coe_lt_coe.mp h) (not_lt.mpr this)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem interior_cylinder_left_eq_empty {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {A : Set (Fin k → X)} (h : interior A = ∅) :
    interior {w : Fin (k + l) → X | w ∘ finSumFinEquiv ∘ Sum.inl ∈ A} = ∅ := by
  have hπ : IsOpenMap fun w : Fin (k + l) → X => w ∘ finSumFinEquiv ∘ Sum.inl :=
    isOpenMap_fst.comp (Fin.appendHomeomorph (X := X) k l).symm.isOpenMap
  have := hπ.preimage_interior_eq_interior_preimage (continuous_pi fun _ => continuous_apply _) A
  rw [h, preimage_empty] at this
  exact this.symm

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem interior_cylinder_right_eq_empty {X : Type*} [TopologicalSpace X] {k l : ℕ}
    {A : Set (Fin l → X)} (h : interior A = ∅) :
    interior {w : Fin (k + l) → X | w ∘ finSumFinEquiv ∘ Sum.inr ∈ A} = ∅ := by
  have hπ : IsOpenMap fun w : Fin (k + l) → X => w ∘ finSumFinEquiv ∘ Sum.inr :=
    isOpenMap_snd.comp (Fin.appendHomeomorph (X := X) k l).symm.isOpenMap
  have := hπ.preimage_interior_eq_interior_preimage (continuous_pi fun _ => continuous_apply _) A
  rw [h, preimage_empty] at this
  exact this.symm

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- The image of the label of an object of `RV[k]` whose set has `RV`-dimension less than `k`
has `RV`-dimension less than `k`. -/
theorem rvDimLT_label_range (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} (W : RVObject M₀ S k)
    (hW : RVDimLT O W.carrier k) :
    RVDimLT O (range fun y : W.carrier => (W.label y : Fin k → RV0 O)) k := by
  classical
  let _ := rvLinearOrder O hO.out
  let lt (x y : Fin W.arity → RV0 O) := toLex x < toLex y
  have hlt := canonical_lex_definable (J := L) O hO.out P S (n := W.arity)
  obtain ⟨N, -, cover⟩ := W.tag_partition lt (fun D hD hanti hne => sat D hD hanti hne)
  let Q (i : Fin N) : Set (Fin W.arity → RV0 O) := W.tagPiece lt i.val
  have hQ (i : Fin N) : isRVSet M₀ S (Q i) := W.tagPiece_definable lt hlt i.val
  have hQW (i : Fin N) : Q i ⊆ W.carrier := fun _ hx => hx.1
  let R (i : Fin N) := restrictRVObject W (Q i) (hQ i) (hQW i)
  let Im (i : Fin N) : Set (Fin k → RV0 O) := range fun y : (R i).carrier => ((R i).label y : Fin k → RV0 O)
  have hIm (i : Fin N) : isRVSet M₀ S (Im i) := definable_range_of_rvGraph (R i).label (R i).graph
  have hcover : (range fun y : W.carrier => (W.label y : Fin k → RV0 O)) = ⋃ i, Im i := by
    ext u
    constructor
    · rintro ⟨y, rfl⟩
      have : y.val ∈ ⋃ i : Fin N, W.tagPiece lt i.val := by
        rw [cover]
        exact y.property
      obtain ⟨i, hi⟩ := mem_iUnion.mp this
      exact mem_iUnion.mpr ⟨i, ⟨y.val, hi⟩, rfl⟩
    · intro hu
      obtain ⟨i, ⟨y, rfl⟩⟩ := mem_iUnion.mp hu
      exact ⟨⟨y.val, hQW i y.property⟩, rfl⟩
  have hdim (i : Fin N) : RVDimLT O (Im i) k := by
    have hinj : Function.Injective fun y : (R i).carrier => ((R i).label y : Fin k → RV0 O) :=
      fun a b h => by
        have := W.tagPiece_injective lt (fun a b => lt_trans a b) (fun _ => lt_irrefl _)
          (fun a b ne => lt_or_gt_of_ne (fun he => ne (toLex.injective he))) i.val
          (a₁ := ⟨a.val, a.property⟩) (a₂ := ⟨b.val, b.property⟩) h
        exact Subtype.ext (congrArg (fun z : W.tagPiece lt i.val => (z : Fin W.arity → RV0 O)) this)
    let e : (R i).carrier ≃ Im i := Equiv.ofInjective _ hinj
    have hgraph : SortedDefinableOver M₀ S.carrier
        (rvGraph (X := CanonicalSort O) (fun x : (R i).carrier => (e x).val)) := (R i).graph
    have heq := OrdinaryRVProjectionLaws.dim_eq laws (A := (R i).carrier) (B := Im i)
      ⟨e, hgraph.mono fun _ => subset_univ _⟩
    unfold RVDimLT
    rw [← heq]
    exact RVDimLT.mono O hW (hQW i)
  rw [hcover]
  exact rvDimLT_iUnion laws Im hIm hdim

end Canonical

end Dimension

/-! ### Jacobians of products -/

section Jacobian

omit hO in
theorem gammaJacobian_combine (hO' : IsOrderConvex O) {k l : ℕ} (a c : Fin k → RV0 O)
    (b d : Fin l → RV0 O) :
    gammaJacobian O hO' (combine a b) (combine c d) =
      gammaJacobian O hO' a c * gammaJacobian O hO' b d := by
  simp only [gammaJacobian, Fin.prod_univ_add, combine_castAdd, combine_natAdd]
  rw [mul_inv, mul_mul_mul_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem absGammaJacobian_combine {k l : ℕ} (a c : Fin k → RV0 O) (b d : Fin l → RV0 O) :
    absGammaJacobian O (combine a b) (combine c d) =
      absGammaJacobian O a c * absGammaJacobian O b d := by
  simp only [absGammaJacobian, Fin.prod_univ_add, combine_castAdd, combine_natAdd]
  rw [mul_inv, mul_mul_mul_comm]

theorem signedValue_rvJacobian_combine {k l : ℕ} (a c : Fin k → RV0 O) (b d : Fin l → RV0 O)
    (J J' : Residue O) :
    signedValue O hO.out (rvJacobian O (combine a b) (combine c d) (J * J')) =
      signedValue O hO.out (rvJacobian O a c J) * signedValue O hO.out (rvJacobian O b d J') := by
  rw [signedValue_rvJacobian, signedValue_rvJacobian, signedValue_rvJacobian,
    gammaJacobian_combine, residueRV_mul, map_mul, mul_mul_mul_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem normalizedChart_combine {k l : ℕ} (a : Fin k → RV0 O) (b : Fin l → RV0 O)
    (y : Fin (k + l) → Residue O) :
    normalizedChart O (combine a b) y = combine (normalizedChart O a (y ∘ finSumFinEquiv ∘ Sum.inl))
      (normalizedChart O b (y ∘ finSumFinEquiv ∘ Sum.inr)) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [normalizedChart, combine]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem update_one_comp_inl {k l : ℕ} (b : Fin k) (r : Residue O) :
    Function.update (1 : Fin (k + l) → Residue O) (finSumFinEquiv (Sum.inl b)) r ∘
      finSumFinEquiv ∘ Sum.inl = Function.update (1 : Fin k → Residue O) b r :=
  Function.update_comp_eq_of_injective (1 : Fin (k + l) → Residue O)
    (finSumFinEquiv.injective.comp Sum.inl_injective) b r

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem update_one_comp_inr {k l : ℕ} (b : Fin l) (r : Residue O) :
    Function.update (1 : Fin (k + l) → Residue O) (finSumFinEquiv (Sum.inr b)) r ∘
      finSumFinEquiv ∘ Sum.inr = Function.update (1 : Fin l → Residue O) b r :=
  Function.update_comp_eq_of_injective (1 : Fin (k + l) → Residue O)
    (finSumFinEquiv.injective.comp Sum.inr_injective) b r

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem update_one_comp_inl_of_inr {k l : ℕ} (b : Fin l) (r : Residue O) :
    Function.update (1 : Fin (k + l) → Residue O) (finSumFinEquiv (Sum.inr b)) r ∘
      finSumFinEquiv ∘ Sum.inl = (1 : Fin k → Residue O) :=
  Function.update_comp_eq_of_forall_ne (1 : Fin (k + l) → Residue O) r fun _ h =>
    Sum.inl_ne_inr (finSumFinEquiv.injective h)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem update_one_comp_inr_of_inl {k l : ℕ} (b : Fin k) (r : Residue O) :
    Function.update (1 : Fin (k + l) → Residue O) (finSumFinEquiv (Sum.inl b)) r ∘
      finSumFinEquiv ∘ Sum.inr = (1 : Fin l → Residue O) :=
  Function.update_comp_eq_of_forall_ne (1 : Fin (k + l) → Residue O) r fun _ h =>
    Sum.inr_ne_inl (finSumFinEquiv.injective h)

/-- The normalized partial derivatives of a product map form a block-diagonal matrix. -/
theorem hasNormalizedPartials_combine {k l : ℕ} {φ : (Fin k → RV0 O) → Fin k → RV0 O}
    {ψ : (Fin l → RV0 O) → Fin l → RV0 O} {a : Fin k → RV0 O} {b : Fin l → RV0 O}
    {D : Matrix (Fin k) (Fin k) (Residue O)} {D' : Matrix (Fin l) (Fin l) (Residue O)}
    (hφ : HasNormalizedPartials O φ a D) (hψ : HasNormalizedPartials O ψ b D') :
    HasNormalizedPartials O
      (fun s => combine (φ (s ∘ finSumFinEquiv ∘ Sum.inl)) (ψ (s ∘ finSumFinEquiv ∘ Sum.inr)))
      (combine a b)
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks D 0 0 D')) := by
  intro i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₁₁, normalizedChart_combine, combine_comp_inl,
        update_one_comp_inl]
      simpa [combine] using hφ i j
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, normalizedChart_combine,
        combine_comp_inl, update_one_comp_inl_of_inr, normalizedChart_one]
      simpa [combine] using hasOrderDerivativeAt_const
        (rvResidue O (φ a i / φ a i)) (1 : Residue O)
  | inr i =>
    cases j with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, normalizedChart_combine,
        combine_comp_inr, update_one_comp_inr_of_inl, normalizedChart_one]
      simpa [combine] using hasOrderDerivativeAt_const
        (rvResidue O (ψ b i / ψ b i)) (1 : Residue O)
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, normalizedChart_combine, combine_comp_inr,
        update_one_comp_inr]
      simpa [combine] using hψ i j

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem det_blockDiag_reindex {k l : ℕ} (D : Matrix (Fin k) (Fin k) (Residue O))
    (D' : Matrix (Fin l) (Fin l) (Residue O)) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks D 0 0 D')).det =
      D.det * D'.det := by
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

end Jacobian

/-! ### The product map -/

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

theorem combine_mem_productCarrier {k l : ℕ} {U : RVObject M₀ S k} {V : RVObject M₀ S l}
    {a : Fin U.arity → RV0 O} {b : Fin V.arity → RV0 O} (ha : a ∈ U.carrier)
    (hb : b ∈ V.carrier) : combine a b ∈ RVObject.productCarrier U V := by
  constructor
  · rw [combine_comp_inl]
    exact ha
  · rw [combine_comp_inr]
    exact hb

variable {k l : ℕ} {U U' : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S k}
  {V V' : MuGammaRVObject (canonicalStructure (L := L) O hO.out P) S l}

/-- The map `F × G` on the points of a product. -/
@[expose]
def prodPoint (Fe : U.carrier ≃ U'.carrier) (Ge : V.carrier ≃ V'.carrier)
    (x : (U.prod V).carrier) : (U'.prod V').carrier :=
  ⟨combine (Fe (RVObject.productLeft U.toRVObject V.toRVObject x)).val
      (Ge (RVObject.productRight U.toRVObject V.toRVObject x)).val,
    combine_mem_productCarrier (Fe _).property (Ge _).property⟩

theorem prodPoint_left (Fe : U.carrier ≃ U'.carrier) (Ge : V.carrier ≃ V'.carrier)
    (x : (U.prod V).carrier) :
    RVObject.productLeft U'.toRVObject V'.toRVObject (prodPoint Fe Ge x) =
      Fe (RVObject.productLeft U.toRVObject V.toRVObject x) :=
  Subtype.ext (combine_comp_inl _ _)

theorem prodPoint_right (Fe : U.carrier ≃ U'.carrier) (Ge : V.carrier ≃ V'.carrier)
    (x : (U.prod V).carrier) :
    RVObject.productRight U'.toRVObject V'.toRVObject (prodPoint Fe Ge x) =
      Ge (RVObject.productRight U.toRVObject V.toRVObject x) :=
  Subtype.ext (combine_comp_inr _ _)

theorem prodPoint_symm (Fe : U.carrier ≃ U'.carrier) (Ge : V.carrier ≃ V'.carrier)
    (x : (U.prod V).carrier) : prodPoint Fe.symm Ge.symm (prodPoint Fe Ge x) = x := by
  apply Subtype.ext
  change combine (Fe.symm (RVObject.productLeft U'.toRVObject V'.toRVObject (prodPoint Fe Ge x))).val
    (Ge.symm (RVObject.productRight U'.toRVObject V'.toRVObject (prodPoint Fe Ge x))).val = x.val
  rw [prodPoint_left, prodPoint_right, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact combine_split x.val

/-- The bijection `F × G` of the products. -/
@[expose]
def prodEquiv (Fe : U.carrier ≃ U'.carrier) (Ge : V.carrier ≃ V'.carrier) :
    (U.prod V).carrier ≃ (U'.prod V').carrier where
  toFun := prodPoint Fe Ge
  invFun := prodPoint Fe.symm Ge.symm
  left_inv := prodPoint_symm Fe Ge
  right_inv y := by
    have := prodPoint_symm Fe.symm Ge.symm y
    rwa [Equiv.symm_symm, Equiv.symm_symm] at this

/-- **Products of isomorphisms.** Isomorphisms `F : U → U'` and `G : V → V'` of `μΓRV` give an
isomorphism `U × V → U' × V'`. -/
theorem MuGammaRVObject.isomorphic_prod (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) (F : FormedSet.GammaHom M₀ S U.data U'.data)
    (G : FormedSet.GammaHom M₀ S V.data V'.data) : (U.prod V).Isomorphic (U'.prod V') := by
  classical
  let Fe : U.carrier ≃ U'.carrier := F.toEquiv
  let Ge : V.carrier ≃ V'.carrier := G.toEquiv
  -- the graph of `F × G`
  have hH : SortedDefinableOver M₀ S.carrier
      (rvGraph (X := CanonicalSort O) fun x : (U.prod V).carrier => (prodEquiv Fe Ge x).val) := by
    have hFg : isRVSet M₀ S {w : Fin U.arity ⊕ Fin U'.arity → RV0 O | ∃ x : U.carrier,
        x.val = w ∘ Sum.inl ∧ (Fe x).val = w ∘ Sum.inr} := F.definable
    have hGg : isRVSet M₀ S {w : Fin V.arity ⊕ Fin V'.arity → RV0 O | ∃ x : V.carrier,
        x.val = w ∘ Sum.inl ∧ (Ge x).val = w ∘ Sum.inr} := G.definable
    let pF : Fin U.arity ⊕ Fin U'.arity → Fin (U.prod V).arity ⊕ Fin (U'.prod V').arity :=
      Sum.map (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl)
    let pG : Fin V.arity ⊕ Fin V'.arity → Fin (U.prod V).arity ⊕ Fin (U'.prod V').arity :=
      Sum.map (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr)
    have h := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S) pF hFg)
      (isRVSet_precomp (M := M₀) (S := S) pG hGg)
    unfold isRVSet at h
    convert h using 1
    ext a
    change (∃ x : (U.prod V).carrier, x.val = a .rv ∘ Sum.inl ∧
        (prodPoint Fe Ge x).val = a .rv ∘ Sum.inr) ↔
      (∃ x : U.carrier, x.val = (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl ∧
        (Fe x).val = (a .rv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inl) ∧
      (∃ y : V.carrier, y.val = (a .rv ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inr ∧
        (Ge y).val = (a .rv ∘ Sum.inr) ∘ finSumFinEquiv ∘ Sum.inr)
    constructor
    · rintro ⟨x, hx, hHx⟩
      refine ⟨⟨RVObject.productLeft U.toRVObject V.toRVObject x, ?_, ?_⟩,
        ⟨RVObject.productRight U.toRVObject V.toRVObject x, ?_, ?_⟩⟩
      · change x.val ∘ finSumFinEquiv ∘ Sum.inl = _
        rw [hx]
      · rw [← hHx, ← prodPoint_left Fe Ge x]
        rfl
      · change x.val ∘ finSumFinEquiv ∘ Sum.inr = _
        rw [hx]
      · rw [← hHx, ← prodPoint_right Fe Ge x]
        rfl
    · rintro ⟨⟨x1, hx1, hF1⟩, ⟨y1, hy1, hG1⟩⟩
      have hmem : a .rv ∘ Sum.inl ∈ (U.prod V).carrier := ⟨hx1 ▸ x1.property, hy1 ▸ y1.property⟩
      refine ⟨⟨_, hmem⟩, rfl, ?_⟩
      have e1 : RVObject.productLeft U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = x1 :=
        Subtype.ext hx1.symm
      have e2 : RVObject.productRight U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩ = y1 :=
        Subtype.ext hy1.symm
      change combine (Fe (RVObject.productLeft U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩)).val
        (Ge (RVObject.productRight U.toRVObject V.toRVObject ⟨a .rv ∘ Sum.inl, hmem⟩)).val =
          a .rv ∘ Sum.inr
      rw [e1, e2, hF1, hG1]
      exact combine_split _
  -- the exceptional set
  obtain ⟨BF, hBF, hBFk, hgenF⟩ := F.generic
  obtain ⟨BG, hBG, hBGk, hgenG⟩ := G.generic
  let WF := restrictRVObject U.toRVObject (BF ∩ U.carrier) (isRVSet_inter hBF U.definable)
    inter_subset_right
  let WG := restrictRVObject V.toRVObject (BG ∩ V.carrier) (isRVSet_inter hBG V.definable)
    inter_subset_right
  let ImF : Set (Fin k → RV0 O) := range fun y : WF.carrier => (WF.label y : Fin k → RV0 O)
  let ImG : Set (Fin l → RV0 O) := range fun y : WG.carrier => (WG.label y : Fin l → RV0 O)
  have hImF : isRVSet M₀ S ImF := definable_range_of_rvGraph WF.label WF.graph
  have hImG : isRVSet M₀ S ImG := definable_range_of_rvGraph WG.label WG.graph
  have hImFk : RVDimLT O ImF k :=
    rvDimLT_label_range laws sat WF (RVDimLT.mono O hBFk inter_subset_left)
  have hImGk : RVDimLT O ImG l :=
    rvDimLT_label_range laws sat WG (RVDimLT.mono O hBGk inter_subset_left)
  let Z1 : Set (Fin (k + l) → RV0 O) := {s | s ∘ finSumFinEquiv ∘ Sum.inl ∈ ImF}
  let Z2 : Set (Fin (k + l) → RV0 O) := {s | s ∘ finSumFinEquiv ∘ Sum.inr ∈ ImG}
  have hZ1 : isRVSet M₀ S Z1 := isRVSet_precomp (M := M₀) (S := S) _ hImF
  have hZ2 : isRVSet M₀ S Z2 := isRVSet_precomp (M := M₀) (S := S) _ hImG
  have hZ1k : RVDimLT O Z1 (k + l) := rvDimLT_of_interior_eq_empty
    (interior_cylinder_left_eq_empty (interior_eq_empty_of_rvDimLT hImFk))
  have hZ2k : RVDimLT O Z2 (k + l) := rvDimLT_of_interior_eq_empty
    (interior_cylinder_right_eq_empty (interior_eq_empty_of_rvDimLT hImGk))
  have hZ : isRVSet M₀ S (Z1 ∪ Z2) := SortedDefinableOver.union hZ1 hZ2
  have hB := isRVSet_label_preimage (U.prod V).toRVObject hZ
  have hBk := rvDimLT_label_preimage_small laws sat (U.prod V).toRVObject hZ
    (rvDimLT_union laws hZ1 hZ2 hZ1k hZ2k)
  refine ⟨⟨prodEquiv Fe Ge, hH, ⟨_, hB, hBk, fun (x : (U.prod V).carrier) hx => ?_⟩,
    fun (x : (U.prod V).carrier) => ?_⟩⟩
  · let xL := RVObject.productLeft U.toRVObject V.toRVObject x
    let xR := RVObject.productRight U.toRVObject V.toRVObject x
    have hlab : ((U.prod V).label x : Fin (k + l) → RV0 O) = combine (U.label xL) (V.label xR) :=
      rfl
    have hlab' : ((U'.prod V').label (prodPoint Fe Ge x) : Fin (k + l) → RV0 O) =
        combine (U'.label (Fe xL)) (V'.label (Ge xR)) := by
      change combine (U'.label (RVObject.productLeft U'.toRVObject V'.toRVObject (prodPoint Fe Ge x)))
        (V'.label (RVObject.productRight U'.toRVObject V'.toRVObject (prodPoint Fe Ge x))) = _
      rw [prodPoint_left, prodPoint_right]
    have hxL : xL.val ∉ BF := fun h => hx ⟨x.property, Or.inl (by
      change (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inl ∈ ImF
      rw [hlab, combine_comp_inl]
      exact ⟨⟨xL.val, h, xL.property⟩, rfl⟩)⟩
    have hxR : xR.val ∉ BG := fun h => hx ⟨x.property, Or.inr (by
      change (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inr ∈ ImG
      rw [hlab, combine_comp_inr]
      exact ⟨⟨xR.val, h, xR.property⟩, rfl⟩)⟩
    obtain ⟨JF, ⟨φ, DF, ⟨U0, V0, hU0, hV0, hu0, hv0, hmaps, hiff⟩, hpartF, hdetF⟩, hformF⟩ :=
      hgenF xL hxL
    obtain ⟨JG, ⟨ψ, DG, ⟨U1, V1, hU1, hV1, hu1, hv1, hmaps', hiff'⟩, hpartG, hdetG⟩, hformG⟩ :=
      hgenG xR hxR
    have hcL : Continuous fun s : Fin (k + l) → RV0 O => s ∘ finSumFinEquiv ∘ Sum.inl :=
      continuous_pi fun _ => continuous_apply _
    have hcR : Continuous fun s : Fin (k + l) → RV0 O => s ∘ finSumFinEquiv ∘ Sum.inr :=
      continuous_pi fun _ => continuous_apply _
    refine ⟨JF * JG, ⟨fun s => combine (φ (s ∘ finSumFinEquiv ∘ Sum.inl))
      (ψ (s ∘ finSumFinEquiv ∘ Sum.inr)),
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks DF 0 0 DG),
      ⟨{s | s ∘ finSumFinEquiv ∘ Sum.inl ∈ U0 ∧ s ∘ finSumFinEquiv ∘ Sum.inr ∈ U1},
        {t | t ∘ finSumFinEquiv ∘ Sum.inl ∈ V0 ∧ t ∘ finSumFinEquiv ∘ Sum.inr ∈ V1},
        (hU0.preimage hcL).inter (hU1.preimage hcR), (hV0.preimage hcL).inter (hV1.preimage hcR),
        ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · change (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inl ∈ U0 ∧
        (U.prod V).label x ∘ finSumFinEquiv ∘ Sum.inr ∈ U1
      rw [hlab, combine_comp_inl, combine_comp_inr]
      exact ⟨hu0, hu1⟩
    · change (U'.prod V').label (prodPoint Fe Ge x) ∘ finSumFinEquiv ∘ Sum.inl ∈ V0 ∧
        (U'.prod V').label (prodPoint Fe Ge x) ∘ finSumFinEquiv ∘ Sum.inr ∈ V1
      rw [hlab', combine_comp_inl, combine_comp_inr]
      exact ⟨hv0, hv1⟩
    · intro s hs
      change combine (φ (s ∘ finSumFinEquiv ∘ Sum.inl)) (ψ (s ∘ finSumFinEquiv ∘ Sum.inr)) ∘
          finSumFinEquiv ∘ Sum.inl ∈ V0 ∧
        combine (φ (s ∘ finSumFinEquiv ∘ Sum.inl)) (ψ (s ∘ finSumFinEquiv ∘ Sum.inr)) ∘
          finSumFinEquiv ∘ Sum.inr ∈ V1
      rw [combine_comp_inl, combine_comp_inr]
      exact ⟨hmaps hs.1, hmaps' hs.2⟩
    · intro s hs t ht
      constructor
      · rintro ⟨z, hz⟩
        have hs' : (U.prod V).label z = s := congrArg Prod.fst hz
        have ht' : (U'.prod V').label (prodPoint Fe Ge z) = t := congrArg Prod.snd hz
        have hzl : ((U.prod V).label z : Fin (k + l) → RV0 O) =
            combine (U.label (RVObject.productLeft U.toRVObject V.toRVObject z))
              (V.label (RVObject.productRight U.toRVObject V.toRVObject z)) := rfl
        have hzl' : ((U'.prod V').label (prodPoint Fe Ge z) : Fin (k + l) → RV0 O) =
            combine (U'.label (Fe (RVObject.productLeft U.toRVObject V.toRVObject z)))
              (V'.label (Ge (RVObject.productRight U.toRVObject V.toRVObject z))) :=
          congrArg₂ combine (congrArg U'.label (prodPoint_left Fe Ge z))
            (congrArg V'.label (prodPoint_right Fe Ge z))
        rw [hzl] at hs'
        rw [hzl'] at ht'
        have h1 : t ∘ finSumFinEquiv ∘ Sum.inl = φ (s ∘ finSumFinEquiv ∘ Sum.inl) :=
          (hiff _ hs.1 _ ht.1).mp ⟨RVObject.productLeft U.toRVObject V.toRVObject z,
            Prod.ext (by rw [← hs', combine_comp_inl]; rfl)
              (by rw [← ht', combine_comp_inl]; rfl)⟩
        have h2 : t ∘ finSumFinEquiv ∘ Sum.inr = ψ (s ∘ finSumFinEquiv ∘ Sum.inr) :=
          (hiff' _ hs.2 _ ht.2).mp ⟨RVObject.productRight U.toRVObject V.toRVObject z,
            Prod.ext (by rw [← hs', combine_comp_inr]; rfl)
              (by rw [← ht', combine_comp_inr]; rfl)⟩
        rw [← combine_split t, h1, h2]
      · intro ht'
        obtain ⟨a, ha⟩ := (hiff _ hs.1 _ (hmaps hs.1)).mpr rfl
        obtain ⟨b, hb⟩ := (hiff' _ hs.2 _ (hmaps' hs.2)).mpr rfl
        let z : (U.prod V).carrier :=
          ⟨combine a.val b.val, combine_mem_productCarrier a.property b.property⟩
        have ezl : RVObject.productLeft U.toRVObject V.toRVObject z = a :=
          Subtype.ext (combine_comp_inl _ _)
        have ezr : RVObject.productRight U.toRVObject V.toRVObject z = b :=
          Subtype.ext (combine_comp_inr _ _)
        refine ⟨z, Prod.ext ?_ ?_⟩
        · change combine (U.label (RVObject.productLeft U.toRVObject V.toRVObject z))
            (V.label (RVObject.productRight U.toRVObject V.toRVObject z)) = s
          rw [ezl, ezr]
          have e1 : U.label a = s ∘ finSumFinEquiv ∘ Sum.inl := congrArg Prod.fst ha
          have e2 : V.label b = s ∘ finSumFinEquiv ∘ Sum.inr := congrArg Prod.fst hb
          rw [e1, e2, combine_split]
        · have e1 : U'.label (Fe a) = φ (s ∘ finSumFinEquiv ∘ Sum.inl) := congrArg Prod.snd ha
          have e2 : V'.label (Ge b) = ψ (s ∘ finSumFinEquiv ∘ Sum.inr) := congrArg Prod.snd hb
          have hpl : RVObject.productLeft U'.toRVObject V'.toRVObject (prodPoint Fe Ge z) = Fe a :=
            (prodPoint_left Fe Ge z).trans (congrArg Fe ezl)
          have hpr : RVObject.productRight U'.toRVObject V'.toRVObject (prodPoint Fe Ge z) = Ge b :=
            (prodPoint_right Fe Ge z).trans (congrArg Ge ezr)
          refine (congrArg₂ combine ((congrArg U'.label hpl).trans e1)
            ((congrArg V'.label hpr).trans e2)).trans ?_
          exact ht'.symm
    · change HasNormalizedPartials O _ (combine (U.label xL) (V.label xR)) _
      exact hasNormalizedPartials_combine hpartF hpartG
    · rw [det_blockDiag_reindex, hdetF, hdetG]
    · change ((U.form xL * V.form xR : SignedValueGroup O) : WithZero (SignedValueGroup O)) =
        ((U'.form (RVObject.productLeft U'.toRVObject V'.toRVObject (prodPoint Fe Ge x)) *
          V'.form (RVObject.productRight U'.toRVObject V'.toRVObject (prodPoint Fe Ge x)) :
            SignedValueGroup O) : WithZero (SignedValueGroup O)) *
          signedValue O hO.out (rvJacobian O (combine (U.label xL) (V.label xR))
            ((U'.prod V').label (prodPoint Fe Ge x)) (JF * JG))
      rw [hlab', prodPoint_left, prodPoint_right, signedValue_rvJacobian_combine,
        WithZero.coe_mul, WithZero.coe_mul]
      have hF' : (U.form xL : WithZero (SignedValueGroup O)) = U'.form (Fe xL) *
          signedValue O hO.out (rvJacobian O (U.label xL) (U'.label (Fe xL)) JF) := hformF
      have hG' : (V.form xR : WithZero (SignedValueGroup O)) = V'.form (Ge xR) *
          signedValue O hO.out (rvJacobian O (V.label xR) (V'.label (Ge xR)) JG) := hformG
      rw [hF', hG', mul_mul_mul_comm]
  · let xL := RVObject.productLeft U.toRVObject V.toRVObject x
    let xR := RVObject.productRight U.toRVObject V.toRVObject x
    change ((((U.form xL * V.form xR : SignedValueGroup O)).2 : O.ValueGroupˣ) : O.ValueGroup) =
      (((U'.form (RVObject.productLeft U'.toRVObject V'.toRVObject (prodPoint Fe Ge x)) *
          V'.form (RVObject.productRight U'.toRVObject V'.toRVObject (prodPoint Fe Ge x)) :
            SignedValueGroup O)).2 : O.ValueGroupˣ) *
        absGammaJacobian O (combine (U.label xL) (V.label xR))
          (combine (U'.label (RVObject.productLeft U'.toRVObject V'.toRVObject (prodPoint Fe Ge x)))
            (V'.label (RVObject.productRight U'.toRVObject V'.toRVObject (prodPoint Fe Ge x))))
    rw [prodPoint_left, prodPoint_right, absGammaJacobian_combine, Prod.snd_mul, Prod.snd_mul,
      Units.val_mul, Units.val_mul]
    have hF' : (((U.form xL).2 : O.ValueGroupˣ) : O.ValueGroup) =
        ((U'.form (Fe xL)).2 : O.ValueGroupˣ) * absGammaJacobian O (U.label xL) (U'.label (Fe xL)) :=
      F.everywhere xL
    have hG' : (((V.form xR).2 : O.ValueGroupˣ) : O.ValueGroup) =
        ((V'.form (Ge xR)).2 : O.ValueGroupˣ) * absGammaJacobian O (V.label xR) (V'.label (Ge xR)) :=
      G.everywhere xR
    rw [hF', hG', mul_mul_mul_comm]

end Canonical

end IntegrationTCVF.Section3
