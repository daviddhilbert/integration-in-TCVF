module

public import TCVFSection3.ValueCategories
public import Section4.PiecewiseValueLift
public import Section4.SemilinearBoxDecomposition
public import Section4.DefinableValueFrames
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Algebra.Order.Group
import all Section4.LinearSignTransfer
import all Section4.AffineLifts
import all Section4.SignedValueGeneration

/-!
# Affine partitions adapted to the signs of the volume forms

Lemma 2.29 of the paper (the first paper's Lemma 4.12) writes a definable bijection
`g : I → J` between sets in `Γ^k` piecewise as an affine map `γ ↦ Mγ + δ` with `M ∈ GL_k(𝕂)`.
For an isomorphism `(I, ω) → (J, σ)` of `μΓ[k]` the volume forms satisfy
`ω(α) = σ(g α) jcb_Γ g(α) sgn(det M)` only outside a set of `Γ`-dimension less than `k`
(Definition 3.14). To lift `g` to `RV` with the volume forms (the map `μΓ[*] → μΓRV[*]` of
Remark 3.18), the matrices are chosen so that this identity holds at every point:

* where the identity fails for the matrix `M` of a piece, the point lies on one of finitely many
  affine hyperplanes `a·γ + b = 0` with `a ≠ 0` and `b` in the value group of the base, given by
  the semilinear descriptions (van den Dries, Theorem B) of the piece and of the exceptional set;
* on such a hyperplane `g` is also `γ ↦ M E γ + (M τ + δ)`, where `γ ↦ E γ + τ` is the reflection
  through the hyperplane along a coordinate, and `det (M E) = -det M`.

`exists_adapted_partition` refines a signed affine partition of `g` in this way. The
hyperplanes of a set given by affine tests bound it: a point off them is an interior point
(`mem_interior_of_tests`); affine maps that agree on a nonempty open set have the same linear
part (`matrix_eq_of_eqOn_open`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section4.Polyhedral
open ValueObject FirstOrder Set Topology

set_option backward.isDefEq.respectTransparency false

/-! ### Ordered vector spaces with the order topology -/

section Ordered

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [TopologicalSpace V] [OrderTopology V]

omit [IsOrderedAddMonoid V] in
/-- Multiplication by a scalar is continuous in the order topology. -/
theorem continuous_const_smul_order [IsOrderedAddMonoid V] (c : F) :
    Continuous (fun x : V => c • x) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h := (OrderIso.smulRight (α := F) (β := V) (neg_pos.mpr hc)).continuous
    have : (fun x : V => c • x) = fun x => -((-c) • x) := by funext x; simp
    rw [this]
    exact h.neg
  · simpa using continuous_const
  · exact (OrderIso.smulRight (α := F) (β := V) hc).continuous

/-- A linear form is continuous in the order topology. -/
theorem continuous_linearTest {k : ℕ} (a : Fin k → F) :
    Continuous (fun x : Fin k → V => linearTest a x) := by
  unfold linearTest
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const_smul_order (a i)).comp (continuous_apply i)

/-- A set given by affine tests contains a neighbourhood of each of its points that lies on none
of the hyperplanes of its nonconstant tests. -/
theorem mem_interior_of_tests {k n : ℕ} (a : Fin n → Fin k → F) (b : Fin n → V)
    (accept : (Fin n → Bool) → Prop) {D : Set (Fin k → V)}
    (hD : ∀ x, x ∈ D ↔ accept (fun i => decide (0 ≤ linearTest (a i) x + b i)))
    {x : Fin k → V} (hx : x ∈ D) (hoff : ∀ i, a i ≠ 0 → linearTest (a i) x + b i ≠ 0) :
    x ∈ interior D := by
  classical
  let test (i : Fin n) (y : Fin k → V) := linearTest (a i) y + b i
  have hcont (i : Fin n) : Continuous (test i) :=
    (continuous_linearTest (a i)).add continuous_const
  let W (i : Fin n) : Set (Fin k → V) :=
    if a i = 0 then univ else if 0 < test i x then {y | 0 < test i y} else {y | test i y < 0}
  have hW (i : Fin n) : IsOpen (W i) := by
    simp only [W]
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (hcont i)
    · exact isOpen_lt (hcont i) continuous_const
  have hxW (i : Fin n) : x ∈ W i := by
    simp only [W]
    split_ifs with h0 hpos
    · exact mem_univ x
    · exact hpos
    · exact lt_of_le_of_ne (not_lt.mp hpos) (hoff i h0)
  have same (y : Fin k → V) (hy : ∀ i, y ∈ W i) (i : Fin n) :
      decide (0 ≤ test i y) = decide (0 ≤ test i x) := by
    have hyi := hy i
    simp only [W] at hyi
    split_ifs at hyi with h0 hpos
    · have hlin (z : Fin k → V) : linearTest (a i) z = 0 := by
        simp [linearTest, h0]
      simp [test, hlin]
    · have h1 : 0 ≤ test i y := le_of_lt hyi
      have h2 : 0 ≤ test i x := le_of_lt hpos
      simp [h1, h2]
    · have h1 : ¬ 0 ≤ test i y := not_le.mpr hyi
      have h2 : ¬ 0 ≤ test i x := fun h => hpos (lt_of_le_of_ne h (hoff i h0).symm)
      simp [h1, h2]
  refine mem_interior.mpr ⟨⋂ i, W i, fun y hy => ?_, isOpen_iInter_of_finite hW,
    mem_iInter.mpr hxW⟩
  have hy' := mem_iInter.mp hy
  rw [hD] at hx ⊢
  convert hx using 2
  exact same y hy' _

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F V] in
/-- Affine maps that agree on a nonempty open set have the same linear part. -/
theorem matrix_eq_of_eqOn_open [DenselyOrdered V] [Nontrivial V] {k : ℕ} {M M' : Matrix (Fin k) (Fin k) F}
    {δ δ' : Fin k → V} {U : Set (Fin k → V)} (hU : IsOpen U) {x : Fin k → V} (hx : x ∈ U)
    (h : ∀ y ∈ U, actRows M y + δ = actRows M' y + δ') : M = M' := by
  classical
  ext r l
  let φ : V → Fin k → V := fun t => x + Pi.single l t
  have hφ : Continuous φ :=
    continuous_const.add (continuous_pi fun j => by
      by_cases hj : j = l
      · subst hj
        simp only [Pi.single_eq_same]
        exact continuous_id'
      · simpa [Pi.single_apply, hj] using continuous_const)
  have h0 : φ 0 ∈ U := by simpa [φ] using hx
  obtain ⟨c, d, ⟨hc, hd⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((hU.preimage hφ).mem_nhds h0)
  obtain ⟨t, ht0, htd⟩ := exists_between hd
  have htU : φ t ∈ U := hsub ⟨hc.trans ht0, htd⟩
  have e1 := congrFun (h (φ t) htU) r
  have e0 := congrFun (h x hx) r
  have hrow (N : Matrix (Fin k) (Fin k) F) :
      actRows N (φ t) r = actRows N x r + N r l • t := by
    simp only [actRows, φ, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp only [Pi.add_apply] at e1 e0
  rw [hrow M, hrow M'] at e1
  have key : M r l • t = M' r l • t := by
    have := e1
    rw [add_right_comm, e0, add_right_comm (actRows M' x r)] at this
    exact add_left_cancel (add_right_cancel this)
  have hne : t ≠ 0 := ht0.ne'
  have := sub_eq_zero.mpr key
  rw [← sub_smul, smul_eq_zero] at this
  exact sub_eq_zero.mp (this.resolve_right hne)

end Ordered

/-! ### Reflections through affine hyperplanes -/

section Reflections

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The linear part `y ↦ y - (2/a_j)(a·y) e_j` of the reflection through the hyperplanes
`a·y + b = 0` along the coordinate `j`. -/
@[expose]
def reflectMatrix {k : ℕ} (a : Fin k → F) (j : Fin k) : Matrix (Fin k) (Fin k) F :=
  1 + Matrix.replicateCol (Fin 1) (-(2 / a j) • Pi.single j (1 : F)) * Matrix.replicateRow (Fin 1) a

omit [AddCommGroup V] [Module F V] in
theorem reflectMatrix_apply {k : ℕ} (a : Fin k → F) (j r c : Fin k) :
    reflectMatrix a j r c = (1 : Matrix (Fin k) (Fin k) F) r c +
      (-(2 / a j) * (Pi.single j (1 : F) : Fin k → F) r) * a c := by
  simp [reflectMatrix, Matrix.mul_apply]

omit [AddCommGroup V] [Module F V] in
/-- The reflection reverses orientation. -/
theorem det_reflectMatrix {k : ℕ} {a : Fin k → F} {j : Fin k} (hj : a j ≠ 0) :
    (reflectMatrix a j).det = -1 := by
  unfold reflectMatrix
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one]
    field_simp
    ring
  · intro c _ hc
    simp [hc]
  · simp

/-- The translation part of the reflection: `-(2/a_j) b e_j`. -/
@[expose]
def reflectShift {k : ℕ} (a : Fin k → F) (j : Fin k) (b : V) : Fin k → V :=
  Pi.single j (-(2 / a j) • b)

/-- The reflection is the identity on its hyperplane. -/
theorem reflect_fixes {k : ℕ} {a : Fin k → F} {j : Fin k} {b : V} {y : Fin k → V}
    (hy : linearTest a y + b = 0) :
    actRows (reflectMatrix a j) y + reflectShift a j b = y := by
  funext r
  simp only [Pi.add_apply, actRows, reflectMatrix_apply, add_smul, Finset.sum_add_distrib,
    reflectShift]
  have h1 : ∑ c, (1 : Matrix (Fin k) (Fin k) F) r c • y c = y r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  have h2 : ∑ c, (-(2 / a j) * (Pi.single j (1 : F) : Fin k → F) r * a c) • y c =
      (-(2 / a j) * (Pi.single j (1 : F) : Fin k → F) r) • linearTest a y := by
    simp only [linearTest, Finset.smul_sum, mul_smul]
  rw [h1, h2]
  have hb : linearTest a y = -b := eq_neg_of_add_eq_zero_left hy
  rw [hb]
  by_cases hr : r = j
  · subst hr
    simp only [Pi.single_eq_same, mul_one, smul_neg]
    abel
  · simp [hr]

end Reflections

/-! ### Lower-dimensional sets in `Γ^k` have empty interior -/

section Interior

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Prescribing the signs is continuous into `Γ^k`. -/
theorem continuous_signInsert {k : ℕ} (b : Fin k → SignTypeˣ) :
    @Continuous _ _ (@Pi.topologicalSpace (Fin k) _ fun _ => Preorder.topology (Additive O.ValueGroupˣ))
      (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O)
      (fun z : Fin k → Additive O.ValueGroupˣ =>
        (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O)) := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  let _ : TopologicalSpace SignTypeˣ := ⊥
  let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
  exact continuous_pi fun i => continuous_const.prodMk (continuous_apply i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The values of a tuple in `Γ^k`, as a continuous map. -/
theorem continuous_values {k : ℕ} :
    @Continuous _ _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O)
      (@Pi.topologicalSpace (Fin k) _ fun _ => Preorder.topology (Additive O.ValueGroupˣ))
      (fun (α : Fin k → SignedValueGroup O) (i : Fin k) => Additive.ofMul (α i).2) := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  let _ : TopologicalSpace SignTypeˣ := ⊥
  let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
  exact continuous_pi fun i => continuous_snd.comp (continuous_apply i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A set of `Γ`-dimension less than `k` in `Γ^k` has no interior in any sign stratum. -/
theorem interior_signInsert_preimage_eq_empty {k : ℕ} {N : Set (Fin k → SignedValueGroup O)}
    (hN : GammaDimLT O N k) (b : Fin k → SignTypeˣ) :
    @interior _ (@Pi.topologicalSpace (Fin k) _ fun _ => Preorder.topology (Additive O.ValueGroupˣ))
      ((fun z : Fin k → Additive O.ValueGroupˣ =>
        (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O)) ⁻¹' N) = ∅ := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  let _ : TopologicalSpace SignTypeˣ := ⊥
  have _ : DiscreteTopology SignTypeˣ := ⟨rfl⟩
  let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
  by_contra hne
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let W := interior ((fun z : Fin k → Additive O.ValueGroupˣ =>
    (signInsert (V := Additive O.ValueGroupˣ) b z : Fin k → SignedValueGroup O)) ⁻¹' N)
  let val := fun (α : Fin k → SignedValueGroup O) (i : Fin k) => Additive.ofMul (α i).2
  let S : Set (Fin k → SignedValueGroup O) := (⋂ i, (fun α => (α i).1) ⁻¹' {b i}) ∩ val ⁻¹' W
  have hS : IsOpen S :=
    (isOpen_iInter_of_finite fun i =>
      (isOpen_discrete {b i}).preimage (continuous_fst.comp (continuous_apply i))).inter
      (isOpen_interior.preimage continuous_values)
  have hSN : S ⊆ N := by
    intro α ⟨hs, hw⟩
    have hα : α = (signInsert (V := Additive O.ValueGroupˣ) b (val α) : Fin k → SignedValueGroup O) :=
      funext fun i => Prod.ext (mem_iInter.mp hs i) rfl
    have h := interior_subset hw
    rw [hα]
    exact h
  have hyS : (signInsert (V := Additive O.ValueGroupˣ) b y : Fin k → SignedValueGroup O) ∈ S :=
    ⟨mem_iInter.mpr fun i => rfl, hy⟩
  have hint : (interior N).Nonempty := ⟨_, interior_maximal hSN hS hyS⟩
  have hproj : HasInteriorProjection (k := k) N := by
    refine ⟨Function.Embedding.refl _, ?_⟩
    have : coordinateProjection (Function.Embedding.refl (Fin k)) '' N = N := by
      ext x
      constructor
      · rintro ⟨x1, h1, rfl⟩
        exact h1
      · intro h
        exact ⟨x, h, rfl⟩
    rw [this]
    exact hint
  have hle := le_projectionDimension hproj
  unfold GammaDimLT at hN
  rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty ⟨_, hSN hyS⟩] at hN
  exact absurd (WithBot.coe_lt_coe.mp hN) (not_lt.mpr hle)

end Interior

/-! ### Refinement of a signed affine partition -/

section Refinement

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance adaptedAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance adaptedSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (F) in
/-- Outside `N`, the bijection `e` is affine near each point with a linear part `M` whose
determinant has the sign `ε`: the generic condition of Definition 3.14 on a single piece. -/
@[expose]
def GenericLinearSigns {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)} (e : D ≃ C)
    (ε : D → SignTypeˣ) (N : Set (Fin k → SignedValueGroup O)) : Prop :=
  ∀ x : D, x.val ∉ N → ∃ (M : Matrix (Fin k) (Fin k) F) (U : Set (Fin k → SignedValueGroup O)),
    @IsOpen _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O) U ∧ x.val ∈ U ∧
    ∃ δ : Fin k → Additive O.ValueGroupˣ, (∀ y : D, y.val ∈ U → (∀ j, (y.val j).1 = (x.val j).1) →
      ∀ r, Additive.ofMul ((e y).val r).2 =
        actRows M (fun j => Additive.ofMul (y.val j).2) r + δ r) ∧
    (ε x : SignType) = SignType.sign M.det

omit [LinearOrder F] [IsStrictOrderedRing F] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [LinearOrder K] [IsStrictOrderedRing K] in
theorem actRows_add {k : ℕ} (M : Matrix (Fin k) (Fin k) F) (x y : Fin k → Additive O.ValueGroupˣ) :
    actRows M (x + y) = actRows M x + actRows M y := by
  funext r
  simp [actRows, smul_add, Finset.sum_add_distrib]

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] in
/-- Two signs that differ, the second that of a nonzero element, are opposite. -/
theorem sign_eq_neg_of_ne {s : SignTypeˣ} {d : F} (hd : d ≠ 0)
    (h : (s : SignType) ≠ SignType.sign d) : (s : SignType) = SignType.sign (d * -1) := by
  have h1 : ∀ t : SignTypeˣ, (t : SignType) ≠ -1 → (t : SignType) = 1 := by decide
  have h2 : ∀ t : SignTypeˣ, (t : SignType) ≠ 1 → (t : SignType) = -1 := by decide
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [sign_neg hd] at h
    rw [sign_pos (by linarith : (0 : F) < d * -1)]
    exact h1 s h
  · rw [sign_pos hd] at h
    rw [sign_neg (by linarith : d * -1 < 0)]
    exact h2 s h

variable [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- On a piece of a signed affine partition, the points off finitely many hyperplanes have the
sign of the piece's matrix; the hyperplanes are the nonconstant tests of the semilinear
descriptions of the piece and of the exceptional set. -/
theorem adapted_off_hyperplanes
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)} (e : D ≃ C)
    (p : SignedAffinePartition (JG := JG) G e) (ε : D → SignTypeˣ)
    {N : Set (Fin k → SignedValueGroup O)} (hNdef : A.Definable JS N) (hN : GammaDimLT O N k)
    (generic : GenericLinearSigns F e ε N) (i : Fin p.count) :
    ∃ (m : ℕ) (a : Fin m → Fin k → F) (b : Fin m → G),
      ∀ y ∈ p.domain i, (∀ h, a h ≠ 0 → linearTest (a h) y + (b h : Additive O.ValueGroupˣ) ≠ 0) →
        ∀ x : D, (signInsert (p.inputSign i) y : Fin k → SignedValueGroup O) = x.val →
          (ε x : SignType) = SignType.sign (p.matrix i).val.det := by
  classical
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  have _ : OrderTopology (Additive O.ValueGroupˣ) := ⟨rfl⟩
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  have _ : DenselyOrdered (Additive O.ValueGroupˣ) := inferInstanceAs (DenselyOrdered O.ValueGroupˣ)
  have _ : Nontrivial (Additive O.ValueGroupˣ) := inferInstanceAs (Nontrivial O.ValueGroupˣ)
  have hNi : (G : Set (Additive O.ValueGroupˣ)).Definable JG
      ((fun z : Fin k → Additive O.ValueGroupˣ =>
        (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i) z : Fin k → SignedValueGroup O)) ⁻¹'
          N) :=
    (interpret N).mp hNdef (p.inputSign i)
  obtain ⟨n1, a1, b1, acc1, law1⟩ := (semi _ hNi).affine_tests
  obtain ⟨n2, a2, b2, acc2, law2⟩ := (semi _ (p.definable i)).affine_tests
  refine ⟨n1 + n2, Fin.append a1 a2, Fin.append b1 b2, fun y hy hoff x hx => ?_⟩
  have off1 (j : Fin n1) (hj : a1 j ≠ 0) :
      linearTest (a1 j) y + (b1 j : Additive O.ValueGroupˣ) ≠ 0 := by
    have := hoff (Fin.castAdd n2 j)
    simp only [Fin.append_left] at this
    exact this hj
  have off2 (j : Fin n2) (hj : a2 j ≠ 0) :
      linearTest (a2 j) y + (b2 j : Additive O.ValueGroupˣ) ≠ 0 := by
    have := hoff (Fin.natAdd n1 j)
    simp only [Fin.append_right] at this
    exact this hj
  have hint : y ∈ interior (p.domain i) :=
    mem_interior_of_tests a2 (fun j => (b2 j : Additive O.ValueGroupˣ)) acc2 law2 hy off2
  have hyN : x.val ∉ N := by
    intro hxN
    rw [← hx] at hxN
    have := mem_interior_of_tests a1 (fun j => (b1 j : Additive O.ValueGroupˣ)) acc1 law1 hxN off1
    rw [interior_signInsert_preimage_eq_empty hN] at this
    exact this
  obtain ⟨M, U, hU, hxU, δ, hlaw, hsign⟩ := generic x hyN
  let W := interior (p.domain i) ∩
    (fun z : Fin k → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i) z : Fin k → SignedValueGroup O)) ⁻¹' U
  have hW : IsOpen W := isOpen_interior.inter (hU.preimage (continuous_signInsert _))
  have hyW : y ∈ W := ⟨hint, by
    change (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i) y :
      Fin k → SignedValueGroup O) ∈ U
    rw [hx]
    exact hxU⟩
  have heq : ∀ z ∈ W, actRows (p.matrix i).val z + (Subtype.val ∘ p.intercept i) =
      actRows M z + δ := by
    rintro z ⟨hzD, hzU⟩
    have hzD' : z ∈ p.domain i := interior_subset hzD
    have hmem : (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i) z :
        Fin k → SignedValueGroup O) ∈ D :=
      p.cover.subset (mem_iUnion.mpr ⟨i, z, hzD', rfl⟩)
    let xz : D := ⟨_, hmem⟩
    have h1 := p.action i z hzD' xz rfl
    funext r
    have h2 := hlaw xz hzU (fun j => by rw [← hx]; rfl) r
    rw [h1] at h2
    exact h2
  rw [matrix_eq_of_eqOn_open hW hyW heq]
  exact hsign

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- One piece of a signed affine partition, cut into finitely many pieces with the same affine
map on each of which the sign `ε` is that of the determinant of the chosen matrix. -/
theorem refine_piece
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)} (e : D ≃ C)
    (p : SignedAffinePartition (JG := JG) G e) (ε : D → SignTypeˣ)
    (hε : ∀ s : SignTypeˣ, A.Definable JS {α | ∃ x : D, x.val = α ∧ ε x = s})
    {N : Set (Fin k → SignedValueGroup O)} (hNdef : A.Definable JS N) (hN : GammaDimLT O N k)
    (generic : GenericLinearSigns F e ε N) (i : Fin p.count) :
    ∃ (m : ℕ) (dom : Option (Fin m) → Set (Fin k → Additive O.ValueGroupˣ))
      (mat : Option (Fin m) → (Matrix (Fin k) (Fin k) F)ˣ) (icp : Option (Fin m) → Fin k → G),
      (∀ o, (G : Set (Additive O.ValueGroupˣ)).Definable JG (dom o)) ∧
      (⋃ o, dom o) = p.domain i ∧ Pairwise (fun o o' => Disjoint (dom o) (dom o')) ∧
      (∀ o, ∀ y ∈ dom o, affineLift (mat o) (Subtype.val ∘ icp o) y =
        affineLift (p.matrix i) (Subtype.val ∘ p.intercept i) y) ∧
      (∀ o, ∀ y ∈ dom o, ∀ x : D, (signInsert (p.inputSign i) y : Fin k → SignedValueGroup O) =
        x.val → (ε x : SignType) = SignType.sign (mat o).val.det) := by
  classical
  obtain ⟨m, a, b, key⟩ := adapted_off_hyperplanes interpret semi e p ε hNdef hN generic i
  let σ := SignType.sign (p.matrix i).val.det
  have hdet : (p.matrix i).val.det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse (p.matrix i).inv_val
  let L (s : SignTypeˣ) : Set (Fin k → SignedValueGroup O) := {α | ∃ x : D, x.val = α ∧ ε x = s}
  let Lg := ⋃ s : {s : SignTypeˣ // (s : SignType) = σ}, L s.val
  let Lb := ⋃ s : {s : SignTypeˣ // (s : SignType) ≠ σ}, L s.val
  let ins := fun z : Fin k → Additive O.ValueGroupˣ =>
    (signInsert (V := Additive O.ValueGroupˣ) (p.inputSign i) z : Fin k → SignedValueGroup O)
  let hyp (h : Fin m) : Set (Fin k → Additive O.ValueGroupˣ) :=
    {y | a h ≠ 0 ∧ linearTest (a h) y + (b h : Additive O.ValueGroupˣ) = 0}
  let dom : Option (Fin m) → Set (Fin k → Additive O.ValueGroupˣ) := fun o =>
    o.elim (p.domain i ∩ ins ⁻¹' Lg)
      (fun h => p.domain i ∩ ins ⁻¹' Lb ∩ hyp h ∩ {y | ∀ h' < h, y ∉ hyp h'})
  have hcol (h : Fin m) (hex : ∃ j, a h j ≠ 0) : IsUnit (reflectMatrix (a h) hex.choose).det := by
    rw [det_reflectMatrix hex.choose_spec]
    exact isUnit_one.neg
  let mat : Option (Fin m) → (Matrix (Fin k) (Fin k) F)ˣ := fun o =>
    o.elim (p.matrix i) (fun h => if hex : ∃ j, a h j ≠ 0 then
      p.matrix i * Matrix.nonsingInvUnit (reflectMatrix (a h) hex.choose) (hcol h hex)
      else p.matrix i)
  have hshift (h : Fin m) (j : Fin k) (r : Fin k) :
      actRows (p.matrix i).val (reflectShift (a h) j (b h : Additive O.ValueGroupˣ)) r +
        (p.intercept i r : Additive O.ValueGroupˣ) ∈ G := by
    refine G.add_mem (G.sum_mem fun c _ => G.smul_mem _ ?_) (p.intercept i r).property
    simp only [reflectShift, Pi.single_apply]
    split_ifs
    · exact G.smul_mem _ (b h).property
    · exact G.zero_mem
  let icp : Option (Fin m) → Fin k → G := fun o =>
    o.elim (p.intercept i) (fun h => if hex : ∃ j, a h j ≠ 0 then
      fun r => ⟨_, hshift h hex.choose r⟩ else p.intercept i)
  have hLg : A.Definable JS Lg := definable_iUnion_of_finite fun s => hε s.val
  have hLb : A.Definable JS Lb := definable_iUnion_of_finite fun s => hε s.val
  have hhyp (h : Fin m) : (G : Set (Additive O.ValueGroupˣ)).Definable JG (hyp h) := by
    by_cases h0 : a h = 0
    · have : hyp h = ∅ := by
        ext y
        simp [hyp, h0]
      rw [this]
      exact Set.definable_empty
    · have hf := (lang.addFun (lang.row (a h))
        (JG.definableFun_const (Fin k) (b h).property)).ofPred_eq_const G.zero_mem
      convert hf using 1
      ext y
      simp only [hyp, mem_ofPred_eq, h0, ne_eq, not_false_eq_true, true_and]
      rfl
  have unique {x x' : D} (h : x.val = x'.val) : x = x' := Subtype.ext h
  refine ⟨m, dom, mat, icp, ?_, ?_, ?_, ?_, ?_⟩
  · intro o
    cases o with
    | none => exact (p.definable i).inter ((interpret Lg).mp hLg (p.inputSign i))
    | some h =>
      refine (((p.definable i).inter ((interpret Lb).mp hLb (p.inputSign i))).inter
        (hhyp h)).inter ?_
      have : {y : Fin k → Additive O.ValueGroupˣ | ∀ h' < h, y ∉ hyp h'} =
          ⋂ h' : {h' : Fin m // h' < h}, (hyp h'.val)ᶜ := by
        ext y
        simp
      rw [this]
      exact definable_iInter_of_finite fun h' => (hhyp h'.val).compl
  · apply Subset.antisymm
    · refine iUnion_subset fun o => ?_
      cases o with
      | none => exact inter_subset_left
      | some h => exact fun y hy => hy.1.1.1
    · intro y hy
      have hmem : ins y ∈ D := p.cover.subset (mem_iUnion.mpr ⟨i, y, hy, rfl⟩)
      let x : D := ⟨_, hmem⟩
      by_cases hg : (ε x : SignType) = σ
      · exact mem_iUnion.mpr ⟨none, hy, mem_iUnion.mpr ⟨⟨ε x, hg⟩, x, rfl, rfl⟩⟩
      · have hex : ∃ h, y ∈ hyp h := by
          by_contra hno
          push Not at hno
          exact hg (key y hy (fun h ha hh => hno h ⟨ha, hh⟩) x rfl)
        let S := Finset.univ.filter (fun h => y ∈ hyp h)
        have hS : S.Nonempty := by
          obtain ⟨h, hh⟩ := hex
          exact ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
        refine mem_iUnion.mpr ⟨some (S.min' hS), ⟨⟨⟨hy, mem_iUnion.mpr ⟨⟨ε x, hg⟩, x, rfl, rfl⟩⟩,
          (Finset.mem_filter.mp (S.min'_mem hS)).2⟩, fun h' hlt hh' => ?_⟩⟩
        exact (not_le.mpr hlt) (S.min'_le h' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'⟩))
  · intro o o' hne
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have good_bad (hg : y ∈ ins ⁻¹' Lg) (hb : y ∈ ins ⁻¹' Lb) : False := by
      obtain ⟨⟨s, hs⟩, x, hx, hxs⟩ := mem_iUnion.mp hg
      obtain ⟨⟨s', hs'⟩, x', hx', hxs'⟩ := mem_iUnion.mp hb
      have hxx : x = x' := unique (hx.trans hx'.symm)
      rw [hxx] at hxs
      have hss : s' = s := hxs'.symm.trans hxs
      exact hs' (by rw [hss]; exact hs)
    cases o with
    | none =>
      cases o' with
      | none => exact hne rfl
      | some h' => exact good_bad hy.2 hy'.1.1.2
    | some h =>
      cases o' with
      | none => exact good_bad hy'.2 hy.1.1.2
      | some h' =>
        have hne' : h ≠ h' := fun heq => hne (congrArg some heq)
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · exact hy'.2 h hlt hy.1.2
        · exact hy.2 h' hlt hy'.1.2
  · intro o y hy
    cases o with
    | none => rfl
    | some h =>
      have hyh : y ∈ hyp h := hy.1.2
      have hex : ∃ j, a h j ≠ 0 := Function.ne_iff.mp hyh.1
      simp only [mat, icp, Option.elim, hex, ↓reduceDIte]
      have hfix := reflect_fixes (j := hex.choose) hyh.2
      change actRows ((p.matrix i).val * reflectMatrix (a h) hex.choose) y +
          (fun r => actRows (p.matrix i).val (reflectShift (a h) hex.choose
            (b h : Additive O.ValueGroupˣ)) r + (p.intercept i r : Additive O.ValueGroupˣ)) =
        actRows (p.matrix i).val y + (Subtype.val ∘ p.intercept i)
      conv_rhs => rw [← hfix]
      rw [actRows_mul, actRows_add]
      funext r
      simp only [Pi.add_apply, Function.comp_apply]
      abel
  · intro o y hy x hx
    cases o with
    | none =>
      obtain ⟨⟨s, hs⟩, x', hx', hxs⟩ := mem_iUnion.mp hy.2
      have : x' = x := unique (hx'.trans hx)
      subst this
      rw [hxs]
      exact hs
    | some h =>
      obtain ⟨⟨s, hs⟩, x', hx', hxs⟩ := mem_iUnion.mp hy.1.1.2
      have : x' = x := unique (hx'.trans hx)
      subst this
      have hex : ∃ j, a h j ≠ 0 := Function.ne_iff.mp hy.1.2.1
      simp only [mat, Option.elim, hex, ↓reduceDIte]
      change (ε x' : SignType) =
        SignType.sign ((p.matrix i).val * reflectMatrix (a h) hex.choose).det
      rw [Matrix.det_mul, det_reflectMatrix hex.choose_spec, hxs]
      exact sign_eq_neg_of_ne hdet hs

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A signed affine partition of a bijection between sets in `Γ^k` can be refined so that on
every piece the sign `ε` is the sign of the determinant of the piece's matrix, when this holds
generically (`GenericLinearSigns`). -/
theorem exists_adapted_partition
    (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)} (e : D ≃ C)
    (p : SignedAffinePartition (JG := JG) G e) (ε : D → SignTypeˣ)
    (hε : ∀ s : SignTypeˣ, A.Definable JS {α | ∃ x : D, x.val = α ∧ ε x = s})
    {N : Set (Fin k → SignedValueGroup O)} (hNdef : A.Definable JS N) (hN : GammaDimLT O N k)
    (generic : GenericLinearSigns F e ε N) :
    ∃ q : SignedAffinePartition (JG := JG) G e, ∀ r, ∀ y ∈ q.domain r, ∀ x : D,
      (signInsert (q.inputSign r) y : Fin k → SignedValueGroup O) = x.val →
        (ε x : SignType) = SignType.sign (q.matrix r).val.det := by
  classical
  choose m dom mat icp hdef hcov hdisj hagree hsign using
    fun i => refine_piece interpret lang semi e p ε hε hNdef hN generic i
  let ι := Σ i : Fin p.count, Option (Fin (m i))
  let eqv := Fintype.equivFin ι
  have hdomsub (t : ι) : dom t.1 t.2 ⊆ p.domain t.1 := by
    rw [← hcov t.1]
    exact subset_iUnion (dom t.1) t.2
  have hdisjoint (t t' : ι) (hne : t ≠ t') :
      Disjoint (signInsert (p.inputSign t.1) '' dom t.1 t.2)
        (signInsert (p.inputSign t'.1) '' dom t'.1 t'.2) := by
    obtain ⟨i, o⟩ := t
    obtain ⟨i', o'⟩ := t'
    by_cases hi : i = i'
    · subst hi
      have hoo : o ≠ o' := fun h => hne (by rw [h])
      exact (disjoint_image_iff (signInsert_inj _)).mpr (hdisj i hoo)
    · exact (p.disjoint hi).mono (image_mono (hdomsub ⟨i, o⟩)) (image_mono (hdomsub ⟨i', o'⟩))
  refine ⟨{
    count := Fintype.card ι
    inputSign := fun r => p.inputSign (eqv.symm r).1
    outputSign := fun r => p.outputSign (eqv.symm r).1
    domain := fun r => dom (eqv.symm r).1 (eqv.symm r).2
    definable := fun r => hdef _ _
    matrix := fun r => mat (eqv.symm r).1 (eqv.symm r).2
    intercept := fun r => icp (eqv.symm r).1 (eqv.symm r).2
    cover := ?_
    disjoint := ?_
    action := ?_ }, fun r y hy x hx => hsign _ _ y hy x hx⟩
  · refine Eq.trans ?_ p.cover
    rw [eqv.symm.surjective.iUnion_comp
      (fun t : ι => signInsert (p.inputSign t.1) '' dom t.1 t.2), iUnion_sigma]
    refine iUnion_congr fun i => ?_
    show ⋃ o, signInsert (p.inputSign i) '' dom i o = _
    rw [← image_iUnion, hcov i]
  · intro r r' hne
    exact hdisjoint _ _ (fun h => hne (eqv.symm.injective h))
  · intro r y hy x hx
    change (e x).val = signInsert (p.outputSign (eqv.symm r).1)
      (affineLift (mat (eqv.symm r).1 (eqv.symm r).2)
        (Subtype.val ∘ icp (eqv.symm r).1 (eqv.symm r).2) y)
    rw [hagree _ _ y hy]
    exact p.action _ y (hdomsub (eqv.symm r) hy) x hx

end Refinement

end IntegrationTCVF.Section3
