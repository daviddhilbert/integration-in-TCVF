module

public import TCVFSection3.WeightedSlices
public import TCVFSection3.MonomialSigns
public import TCVFSection3.SignAdaptedPartitions
public import Section4.ValueStratification
import all Section4.RectangleFiberFamilies
import all Section4.DefinableResidueMatrices
import all Section4.CanonicalChartMaps
import all Section4.Subrectangles
import all Section4.HomogeneousMatchedPieces
import all Section4.MatchedRectangleWeights
import all Section4.SignedValueGeneration

/-!
# Matched slices of residue degree zero

When the matched rectangles have no residue coordinates, the sign of the volume form matters and
is read off the normalized Jacobian of the isomorphism. On an independent fibre the bijection read
in the charts is affine (`slice_shear`), so the isomorphism is, in the labels, the composite of
explicit monomial maps along residue fibres, and its normalized Jacobian has the sign of
`det M' · det A · det M` (`normalizedPartials_eq_of_monomial`): the value bijection satisfies the
signed identity of a morphism of `μΓ` at every independent point where the isomorphism has a
Jacobian. The points where it fails form a definable set with no independent tuple, hence with
empty interior (the saturation of the value group: `RealizesAffineAvoidance`, and pivot hyperplanes
are nowhere dense), hence of `Γ`-dimension less than the degree.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.ValueObject
open GeneralizedEuler.Section4.NormalRectangle FirstOrder Set Topology Filter

set_option backward.isDefEq.respectTransparency false

/-! ### Pivot hyperplanes are nowhere dense -/

section Pivots

variable {F V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module F V] [IsStrictOrderedModule F V]
  [TopologicalSpace V] [OrderTopology V] [DenselyOrdered V] [Nontrivial V]
  (G : Submodule F V)

/-- A pivot hyperplane is closed with empty interior. -/
theorem pivot_isNowhereDense {n : ℕ} (p : ValuePivot G n) :
    IsNowhereDense (Set.range p.frame.eval) := by
  have hrange : Set.range p.frame.eval = {x : Fin (n + 1) → V | x p.index =
      (∑ i, p.coefficients i • x (p.index.succAbove i)) + p.offset.val} :=
    Set.ext fun x => p.mem_range x
  rw [hrange]
  have hclosed : IsClosed {x : Fin (n + 1) → V | x p.index =
      (∑ i, p.coefficients i • x (p.index.succAbove i)) + p.offset.val} :=
    isClosed_eq (continuous_apply _) ((continuous_finsetSum _ fun i _ =>
      (continuous_const_smul_order (F := F) (V := V) (p.coefficients i)).comp
        (continuous_apply _)).add continuous_const)
  rw [hclosed.isNowhereDense_iff]
  apply eq_empty_of_forall_notMem
  intro x hx
  let line : V → (Fin (n + 1) → V) := fun t => Function.update x p.index (x p.index + t)
  have hcont : Continuous line :=
    continuous_pi fun j => by
      by_cases hj : j = p.index
      · subst hj
        simp only [line, Function.update_self]
        exact continuous_const.add continuous_id
      · simp only [line, Function.update_of_ne hj]
        exact continuous_const
  have h0 : line 0 = x := by simp [line]
  have hnhds : line ⁻¹' interior {x : Fin (n + 1) → V | x p.index =
      (∑ i, p.coefficients i • x (p.index.succAbove i)) + p.offset.val} ∈ 𝓝 (0 : V) :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (h0.symm ▸ hx))
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  obtain ⟨t, ht0, htu⟩ := exists_between hlu.2
  have ht := interior_subset (hsub ⟨hlu.1.trans ht0, htu⟩)
  have hx' := interior_subset hx
  simp only [mem_ofPred_eq, line, Function.update_self] at ht hx'
  have hrest : ∀ i, Function.update x p.index (x p.index + t) (p.index.succAbove i) =
      x (p.index.succAbove i) := fun i =>
    Function.update_of_ne (Fin.succAbove_ne p.index i) _ _
  simp only [hrest] at ht
  rw [← hx'] at ht
  exact ht0.ne' (add_eq_left.mp ht)

include G in
/-- A set covered by finitely many pivot hyperplanes has empty interior. -/
theorem interior_eq_empty_of_pivots {n : ℕ} {D : Set (Fin (n + 1) → V)}
    (s : Finset (ValuePivot G n)) (h : ∀ x ∈ D, ∃ p ∈ s, x ∈ Set.range p.frame.eval) :
    interior D = ∅ := by
  have hnd : IsNowhereDense (⋃ p ∈ s, Set.range p.frame.eval) :=
    IsNowhereDense.biUnion fun p _ => pivot_isNowhereDense G p
  have hsub : D ⊆ ⋃ p ∈ s, Set.range p.frame.eval := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := h x hx
    exact mem_biUnion hp hxp
  have := (hnd.mono hsub)
  unfold IsNowhereDense at this
  exact eq_empty_of_subset_empty (this ▸ interior_mono subset_closure)

variable {JG : Language} [JG.Structure V]

/-- **A definable set with no independent tuple has empty interior**, by the saturation of the
value group. -/
theorem interior_eq_empty_of_no_independent
    (sat : RealizesAffineAvoidance G (fun _ D => (G : Set V).Definable JG D)) {n : ℕ}
    {D : Set (Fin n → V)} (hD : (G : Set V).Definable JG D)
    (h : ¬∃ x ∈ D, LinearIndependent F (G.mkQ ∘ x)) : interior D = ∅ := by
  cases n with
  | zero =>
    have hD0 : D = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h ⟨x, hx, linearIndependent_empty_type⟩
    rw [hD0, interior_empty]
  | succ n =>
    obtain ⟨s, hs⟩ := finite_pivot_cover sat hD h
    exact interior_eq_empty_of_pivots G s hs

end Pivots

/-! ### Signs -/

section Signs

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The sign of a nonzero element, as a unit of `ℤ`. -/
@[expose]
def zsgn (x : R) : ℤˣ := if 0 < x then 1 else -1

theorem zsgn_mul {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : zsgn (x * y) = zsgn x * zsgn y := by
  unfold zsgn
  rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2
  · simp [mul_pos_of_neg_of_neg h1 h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
  · simp [not_lt.mpr (mul_neg_of_neg_of_pos h1 h2).le, not_lt.mpr h1.le, h2]
  · simp [not_lt.mpr (mul_neg_of_pos_of_neg h1 h2).le, h1, not_lt.mpr h2.le]
  · simp [mul_pos h1 h2, h1, h2]

theorem zsgn_inv (x : R) : zsgn x⁻¹ = zsgn x := by
  unfold zsgn
  simp [inv_pos]

omit [IsStrictOrderedRing R] in
theorem zsgn_embed {R' : Type*} [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    (ι : R →+* R') (hι : StrictMono ι) (x : R) : zsgn (ι x) = zsgn x := by
  unfold zsgn
  have h0 : ι 0 = 0 := map_zero ι
  by_cases hx : 0 < x
  · have : 0 < ι x := h0 ▸ hι hx
    simp [hx, this]
  · have : ¬ 0 < ι x := fun h => hx (hι.lt_iff_lt.mp (h0 ▸ h))
    simp [hx, this]

omit [IsStrictOrderedRing R] in
theorem detSign_eq_zsgn {k : ℕ} (M : Matrix (Fin k) (Fin k) R) : detSign M = zsgn M.det := rfl

end Signs

/-! ### Rectangles of residue degree zero -/

section ZeroDegree

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
  [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance zeroAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance zeroSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

/-- The coordinates of the labels and the value coordinates of a rectangle of residue degree
zero. -/
@[expose]
def WRect.valueEquiv {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (hm0 : R.rect.m = 0) : Fin k ≃ Fin R.rect.r :=
  haveI : IsEmpty (Fin R.rect.m) := by rw [hm0]; infer_instance
  R.canon.symm.trans (Equiv.emptySum (Fin R.rect.m) (Fin R.rect.r))

omit [LinearOrder F] in
theorem WRect.comp_canon_symm {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (hm0 : R.rect.m = 0) {β : Type*} (p : Fin R.rect.m ⊕ Fin R.rect.r → β) :
    p ∘ R.canon.symm = (p ∘ Sum.inr) ∘ R.valueEquiv hm0 := by
  have : IsEmpty (Fin R.rect.m) := by rw [hm0]; infer_instance
  funext α
  simp only [Function.comp_apply, WRect.valueEquiv, Equiv.trans_apply]
  rcases h : R.canon.symm α with e | b
  · exact isEmptyElim e
  · rfl

omit [LinearOrder F] in
/-- The value coordinate of a coordinate of the labels has the same index. -/
theorem WRect.valueEquiv_val {k : ℕ}
    (R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k)
    (hm0 : R.rect.m = 0) (α : Fin k) : ((R.valueEquiv hm0 α : Fin R.rect.r) : ℕ) = α := by
  have : IsEmpty (Fin R.rect.m) := by rw [hm0]; infer_instance
  rcases h : R.canon.symm α with e | b
  · exact isEmptyElim e
  · have hb : R.valueEquiv hm0 α = b := by
      simp only [WRect.valueEquiv, Equiv.trans_apply, h]
      rfl
    have hα : R.canon (Sum.inr b) = α := by rw [← h, Equiv.apply_symm_apply]
    rw [hb, ← hα]
    simp [WRect.canon, finSumFinEquiv_apply_right, hm0]

omit [LinearOrder K] [IsStrictOrderedRing K] hO [Field F] [LinearOrder F]
  [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem signTypeUnitToInt_ite {R : Type*} [Field R] [LinearOrder R] (x : R) :
    signTypeUnitToInt (if 0 < x then 1 else -1) = zsgn x := by
  unfold zsgn signTypeUnitToInt
  split_ifs <;> simp_all

end ZeroDegree

section PointSign

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance pointAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance pointSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

variable (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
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
  {k : ℕ} {X Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
  {X' : Set (Fin X.arity → RV0 O)} {Y' : Set (Fin Y.arity → RV0 O)}

include agrees units clamp powers base qe pd in
/-- **The signed identity of the value bijection at an independent point of residue degree
zero** where the isomorphism has a normalized Jacobian. -/
theorem slice_signed_point (Φ : X.Hom Y)
    (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y')
    (i : Fin C.n) (j : Fin D.n) (hm0 : (C.family i).m = 0)
    (height : (C.family i).r = (D.family j).r)
    (q : MatchingSlice (Fin (C.family i).r → Additive O.ValueGroupˣ)
      (Fin (D.family j).r → Additive O.ValueGroupˣ) (Fin (C.family i).m → Residue O)
      (Fin (D.family j).m → Residue O))
    (slice : ∀ a b, (a, b) ∈ q.values → ∀ u w, (u, w) ∈ q.residues ↔
      ((a, b), u, w) ∈ labelMatching C.family pull (linearValueSection v hv s hs) D.family
        (coverMap Φ hΦ C D) i j)
    {Bset : Set (Fin X.arity → RV0 O)}
    (hB : ∀ x : X.carrier, x.val ∉ Bset → ∃ Jr : Residue O,
      HasNormalizedJacobian O (X.data.correspondence Y.data Φ.toEquiv) (X.label x)
        (Y.label (Φ.toEquiv x)) Jr ∧
      (X.form x : WithZero (SignedValueGroup O)) = Y.form (Φ.toEquiv x) *
        signedValue O hO.out (rvJacobian O (X.label x) (Y.label (Φ.toEquiv x)) Jr))
    (M : (Matrix (Fin (C.family i).r) (Fin (C.family i).r) F)ˣ)
    (δ : Fin (C.family i).r → G)
    (a : Fin (C.family i).r → Additive O.ValueGroupˣ)
    (b : Fin (D.family j).r → Additive O.ValueGroupˣ) (hab : (a, b) ∈ q.values)
    (haff : ∀ r', b (finCongr height r') = ∑ c, M.val r' c • a c + (δ r').val)
    (ind : LinearIndependent F (G.mkQ ∘ a))
    (u₀ : Fin (C.family i).m → v.ker) (hu₀ : u₀ ∈ (C.family i).units)
    (w₀ : Fin (D.family j).m → v.ker) (hw₀ : w₀ ∈ (D.family j).units)
    (huw : (kernelResidue v ∘ u₀, kernelResidue v ∘ w₀) ∈ q.residues)
    (x : Fin (C.family i).r → Additive (PositiveRV O)) (hxa : v ∘ x = a)
    (hxv : v ∘ x ∈ (C.family i).values) (hbv : b ∈ (D.family j).values)
    (hpt : (C.point (pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨x, hxv⟩⟩)).val ∉ Bset) :
    (C.rect i).form (positiveValueLabel O ∘ a) = (D.rect j).form (positiveValueLabel O ∘ b) *
      ((∏ t, positiveValueLabel O (a t))⁻¹ * ∏ t, positiveValueLabel O (b t)) *
      ((if 0 < M.val.det then 1 else -1 : SignTypeˣ), 1) := by
  classical
  have hab' : (v ∘ x, b) ∈ q.values := by rw [hxa]; exact hab
  obtain ⟨y, hy, hyb, hfy⟩ := slice_point C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j
    q slice u₀ hu₀ x hxv b hbv w₀ hw₀ hab' huw
  let Am : Matrix (Fin (D.family j).r) (Fin (C.family i).r) F :=
    fun a' c => M.val ((finCongr height).symm a') c
  have hA : ∀ a', G.mkQ (v (y a')) = ∑ c, Am a' c • G.mkQ (v (x c)) := fun a' => by
    have h1 : v (y a') = b a' := congrFun hyb a'
    have h2 := haff ((finCongr height).symm a')
    rw [Equiv.apply_symm_apply] at h2
    have hδ : G.mkQ ((δ ((finCongr height).symm a')).val) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (δ _).property
    rw [h1, h2, map_add, map_sum, hδ, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, ← hxa]
    rfl
  have ind' : LinearIndependent F (G.mkQ ∘ v ∘ x) := by rw [hxa]; exact ind
  have hm0' : (D.family j).m = 0 := by
    have h1 := (C.family i).degree
    have h2 := (D.family j).degree
    omega
  -- the point, its image, and the Jacobian of `Φ` there
  have hspec := (coverMap_spec Φ hΦ C D _ _).mp hfy
  obtain ⟨Jr, hJ, hform⟩ := hB _ hpt
  have hsign := chart_signed_identity Φ (C.chart i) (D.chart j) _ _ hspec hform
  obtain ⟨φ, Dm, hloc, hpar, hdet⟩ := hJ
  let πc := (C.rect i).valueEquiv hm0
  let πd := (D.rect j).valueEquiv hm0'
  have hπ : ∀ α, (finCongr height).symm (πd α) = πc α := fun α => by
    apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
    exact ((D.rect j).valueEquiv_val hm0' α).trans ((C.rect i).valueEquiv_val hm0 α).symm
  let Ahat : Matrix (Fin k) (Fin k) F := fun α β => Am (πd α) (πc β)
  have hAhat : Ahat = M.val.submatrix πc πc := by
    funext α β
    simp only [Ahat, Am, Matrix.submatrix_apply, hπ]
  have hlabC (z : Fin (C.family i).r → Additive (PositiveRV O)) (hz : v ∘ z ∈ (C.family i).values) :
      X.label (C.point (pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨z, hz⟩⟩)) =
        scaledMonomial O P (C.chart i).c (C.chart i).M 1 (codeTuple O (z ∘ πc)) := by
    change X.label ((C.chart i).toFun _) = _
    rw [(C.chart i).label, WRect.comp_canon_symm _ hm0]
    rfl
  have hlabD (z : Fin (D.family j).r → Additive (PositiveRV O)) (hz : v ∘ z ∈ (D.family j).values) :
      Y.label (D.point (pack D.family pull ⟨⟨j, ⟨w₀, hw₀⟩⟩, ⟨z, hz⟩⟩)) =
        scaledMonomial O P (D.chart j).c (D.chart j).M 1 (codeTuple O (z ∘ πd)) := by
    change Y.label ((D.chart j).toFun _) = _
    rw [(D.chart j).label, WRect.comp_canon_symm _ hm0']
    rfl
  have hu := hlabC x hxv
  have hw : Y.label (Φ.toEquiv (C.point (pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨x, hxv⟩⟩))) =
      scaledMonomial O P (D.chart j).c (D.chart j).M 1 (codeTuple O (y ∘ πd)) := by
    rw [hspec]
    exact hlabD y hy
  have hC : ∀ z' : Fin k → Additive (PositiveRV O), (∀ β, v (z' β) = 0) →
      (scaledMonomial O P (C.chart i).c (C.chart i).M 1 (codeTuple O (x ∘ πc + z')),
        scaledMonomial O P (D.chart j).c (D.chart j).M 1 (codeTuple O (y ∘ πd + actRows Ahat z'))) ∈
        X.data.correspondence Y.data Φ.toEquiv := by
    intro z' hz'
    let z : Fin (C.family i).r → Additive (PositiveRV O) := z' ∘ πc.symm
    obtain ⟨hxz, hyz, hfz⟩ := slice_shear C.family pull hv s hs D.family (coverMap Φ hΦ C D)
      (coverMap_graph pull Φ hΦ C D) g agrees units clamp powers base qe i j u₀ hu₀ x hxv ind'
      w₀ hw₀ y hy hfy Am hA z (fun c => hz' _)
    have hspec' := (coverMap_spec Φ hΦ C D _ _).mp hfz
    refine ⟨C.point (pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨x + z, hxz⟩⟩), Prod.ext ?_ ?_⟩
    · change X.label _ = _
      rw [hlabC]
      congr 2
      funext β
      simp [z]
    · change Y.label (Φ.toEquiv _) = _
      rw [hspec', hlabD]
      congr 2
      funext α
      simp only [Function.comp_apply, Pi.add_apply, actRows, z, Ahat]
      congr 1
      exact (Fintype.sum_equiv πc (fun β => Am (πd α) (πc β) • z' β)
        (fun c => Am (πd α) c • z' (πc.symm c)) (fun β => by simp)).symm
  have hMc : IsUnit (C.chart i).M.det := isUnit_iff_ne_zero.mpr (C.chart i).det_ne
  have hDm := normalizedPartials_eq_of_monomial hv hs powers pd hloc hpar (C.chart i).c
    (D.chart j).c (C.chart i).c_ne (D.chart j).c_ne (C.chart i).M (D.chart j).M Ahat hMc
    (x ∘ πc) (y ∘ πd) hu hw hC
  -- the sign of the normalized Jacobian
  have hJr : Jr = pd.embed ((D.chart j).M * Ahat * (C.chart i).M⁻¹).det := by
    rw [← hdet, hDm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdetA : Ahat.det = M.val.det := by
    rw [hAhat]
    exact Matrix.det_submatrix_equiv_self πc M.val
  have hMd0 := (D.chart j).det_ne
  have hMc0 := (C.chart i).det_ne
  have hM0 : M.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse M.inv_val
  have hdetE : ((D.chart j).M * Ahat * (C.chart i).M⁻¹).det =
      (D.chart j).M.det * M.val.det * ((C.chart i).M.det)⁻¹ := by
    rw [Matrix.det_mul, Matrix.det_mul, hdetA, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hzJ : zsgn Jr = zsgn (D.chart j).M.det * zsgn M.val.det * zsgn (C.chart i).M.det := by
    rw [hJr, zsgn_embed pd.embed pd.strictMono, hdetE,
      zsgn_mul (mul_ne_zero hMd0 hM0) (inv_ne_zero hMc0), zsgn_mul hMd0 hM0, zsgn_inv]
  have hJ0 : Jr ≠ 0 := by
    rw [hJr]
    exact (map_ne_zero pd.embed).mpr (hdetE ▸ mul_ne_zero (mul_ne_zero hMd0 hM0) (inv_ne_zero hMc0))
  have hlabJ : signedLabel O hO.out (residueRV O Jr) = signElement O (zsgn Jr) := by
    apply WithZero.coe_injective
    rw [signedLabel_coe O hO.out (residueRV_ne_zero hJ0), signedValue_residueRV_of_ne_zero hJ0,
      signTypeUnitToInt_ite]
  -- the forms and the Jacobian at the two points
  have hsrc : (C.rect i).formAt (pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨x, hxv⟩⟩).2.val =
      (C.rect i).form (positiveValueLabel O ∘ a) := by
    unfold WRect.formAt
    congr 1
    funext t
    change signedLabel O hO.out (codeTuple O x t) = positiveValueLabel O (a t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hxa t)
  have htgt : (D.rect j).formAt (pack D.family pull ⟨⟨j, ⟨w₀, hw₀⟩⟩, ⟨y, hy⟩⟩).2.val =
      (D.rect j).form (positiveValueLabel O ∘ b) := by
    unfold WRect.formAt
    congr 1
    funext t
    change signedLabel O hO.out (codeTuple O y t) = positiveValueLabel O (b t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hyb t)
  have hp1 := WChart.prod_sl hv hs (C.chart i)
    (pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨x, hxv⟩⟩).2.property
  have hp2 := WChart.prod_sl hv hs (D.chart j)
    (pack D.family pull ⟨⟨j, ⟨w₀, hw₀⟩⟩, ⟨y, hy⟩⟩).2.property
  have hq1 : ∏ t, signedLabel O hO.out
      ((pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨x, hxv⟩⟩).2.val (Sum.inr t)) =
      ∏ t, positiveValueLabel O (a t) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    change signedLabel O hO.out (codeTuple O x t) = positiveValueLabel O (a t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hxa t)
  have hq2 : ∏ t, signedLabel O hO.out
      ((pack D.family pull ⟨⟨j, ⟨w₀, hw₀⟩⟩, ⟨y, hy⟩⟩).2.val (Sum.inr t)) =
      ∏ t, positiveValueLabel O (b t) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    change signedLabel O hO.out (codeTuple O y t) = positiveValueLabel O (b t)
    rw [signedLabel_codeTuple v hv]
    exact congrArg (positiveValueLabel O) (congrFun hyb t)
  have hjac : valueJacobian O ((C.chart i).sl (pack C.family pull ⟨⟨i, ⟨u₀, hu₀⟩⟩, ⟨x, hxv⟩⟩).2.val)
      ((D.chart j).sl (pack D.family pull ⟨⟨j, ⟨w₀, hw₀⟩⟩, ⟨y, hy⟩⟩).2.val) =
      (∏ t, positiveValueLabel O (a t))⁻¹ * ∏ t, positiveValueLabel O (b t) := by
    simp only [valueJacobian]
    rw [hp1, hp2]
    exact congrArg₂ (fun u w => u⁻¹ * w) hq1 hq2
  have hsgnM : (((if 0 < M.val.det then 1 else -1 : SignTypeˣ), 1) : SignedValueGroup O) =
      signElement O (zsgn M.val.det) := by
    rw [← signTypeUnitToInt_ite, signElement_signTypeUnitToInt]
  rw [← hsrc, hsign, htgt, hjac, hlabJ, hsgnM]
  simp only [mul_assoc]
  congr 2
  rw [← map_mul, ← map_mul, hzJ, detSign_eq_zsgn, detSign_eq_zsgn]
  congr 1
  have e : zsgn (C.chart i).M.det * (zsgn (D.chart j).M.det *
      (zsgn (D.chart j).M.det * zsgn M.val.det * zsgn (C.chart i).M.det)) =
      (zsgn (C.chart i).M.det * zsgn (C.chart i).M.det) *
        (zsgn (D.chart j).M.det * zsgn (D.chart j).M.det) * zsgn M.val.det := by ac_rfl
  rw [e, Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

/-! ### Fibres and chart preimages -/

omit [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
/-- The positive points of `RV^n` over given values form an open set. -/
theorem isOpen_valueFiber {n : ℕ} (c : Fin n → O.ValueGroupˣ) :
    IsOpen {t : Fin n → RV0 O | ∀ i, IsPositiveRV O (t i) ∧
      unsignedValue O (t i) = ((c i : O.ValueGroupˣ) : O.ValueGroup)} := by
  let _ := rvLinearOrder O hO.out
  have _ : OrderTopology (RV0 O) := ⟨rfl⟩
  have hset : {t : Fin n → RV0 O | ∀ i, IsPositiveRV O (t i) ∧
      unsignedValue O (t i) = ((c i : O.ValueGroupˣ) : O.ValueGroup)} =
      ⋂ i, (fun t : Fin n → RV0 O => t i) ⁻¹'
        (Set.Ioi 0 ∩ unsignedValue O ⁻¹' {((c i : O.ValueGroupˣ) : O.ValueGroup)}) := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_inter_iff, mem_Ioi,
      mem_singleton_iff]
    exact forall_congr' fun i => and_congr_left' (isPositiveRV_iff_pos O hO.out)
  rw [hset]
  exact isOpen_iInter_of_finite fun i => (isOpen_Ioi.inter
    (unsignedValue_fiber_isOpen O hO.out (Units.ne_zero _))).preimage (continuous_apply i)

include hv hs in
omit hO [LinearOrder F] [IsStrictOrderedRing F] in
/-- The fibre over a value tuple is nonempty. -/
theorem valueFiber_nonempty {n : ℕ} (c : Fin n → Additive O.ValueGroupˣ) :
    (codeTuple O (s ∘ c) : Fin n → RV0 O) ∈ {t : Fin n → RV0 O | ∀ i, IsPositiveRV O (t i) ∧
      unsignedValue O (t i) = (((c i).toMul : O.ValueGroupˣ) : O.ValueGroup)} := by
  intro i
  refine ⟨positiveRVToRV0_pos O _, ?_⟩
  change unsignedValue O (positiveRVToRV0 O (s (c i)).toMul) = _
  rw [← positiveValueMap_coe]
  have h := hv (s (c i))
  rw [show v (s (c i)) = c i from LinearMap.congr_fun hs (c i)] at h
  exact congrArg (fun z => ((Additive.toMul z : O.ValueGroupˣ) : O.ValueGroup)) h.symm

variable (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))

include laws in
omit [IsStrictOrderedRing F] in
/-- **The preimage under a chart of a set of small dimension has empty interior.** -/
theorem interior_chart_preimage_eq_empty
    {R : WRect (S := S) (v := v) (G := G) (JG := JG) (JS := JS) (A := A) k} (gc : WChart R X)
    {Bset : Set (Fin X.arity → RV0 O)} (hB : isRVSet M₀ S Bset) (hdim : RVDimLT O Bset k) :
    interior {t : Fin k → RV0 O | ∃ p : R.rect.points, p.val ∘ R.canon.symm = t ∧
      (gc.toFun p).val ∈ Bset} = ∅ := by
  apply interior_eq_empty_of_rvDimLT
  set Z := {t : Fin k → RV0 O | ∃ p : R.rect.points, p.val ∘ R.canon.symm = t ∧
      (gc.toFun p).val ∈ Bset} with hZ
  let φ : Z → Fin X.arity → RV0 O := fun t => (gc.toFun t.property.choose).val
  have hp : ∀ t : Z, t.property.choose.val ∘ R.canon.symm = t.val :=
    fun t => t.property.choose_spec.1
  have hinj : Function.Injective φ := by
    intro t t' h
    have h1 := gc.injective (Subtype.ext h)
    apply Subtype.ext
    rw [← hp t, ← hp t', h1]
  have hZ'B : Set.range φ ⊆ Bset := by
    rintro _ ⟨t, rfl⟩
    exact t.property.choose_spec.2
  let e : Z ≃ Set.range φ := Equiv.ofInjective φ hinj
  have hgraph : SortedDefinableOver M₀ (fun _ => Set.univ)
      (rvGraph (X := CanonicalSort O) (fun t : Z => (e t).val)) := by
    have hg := isRVSet_inter (isRVSet_precomp (M := M₀) (S := S)
      (Sum.map R.canon id : (Fin R.rect.m ⊕ Fin R.rect.r) ⊕ Fin X.arity → Fin k ⊕ Fin X.arity)
      gc.graph) (isRVSet_precomp (M := M₀) (S := S) Sum.inr hB)
    unfold isRVSet at hg
    refine SortedDefinableOver.mono (A := S.carrier) ?_ (fun _ => subset_univ _)
    convert hg using 1
    ext w
    constructor
    · rintro ⟨t, ht, hφ⟩
      refine ⟨⟨t.property.choose, ?_, ?_⟩, ?_⟩
      · funext a
        have := congrFun (hp t) (R.canon a)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
        rw [this, ht]
        rfl
      · exact hφ
      · change w .rv ∘ Sum.inr ∈ Bset
        rw [← hφ]
        exact t.property.choose_spec.2
    · rintro ⟨⟨p, hp1, hp2⟩, hpB⟩
      have htZ : w .rv ∘ Sum.inl ∈ Z := by
        refine ⟨p, ?_, ?_⟩
        · funext α
          have := congrFun hp1 (R.canon.symm α)
          simp only [Function.comp_apply, Sum.map_inl, Equiv.apply_symm_apply] at this
          exact this
        · rw [hp2]
          exact hpB
      refine ⟨⟨w .rv ∘ Sum.inl, htZ⟩, rfl, ?_⟩
      change (gc.toFun (htZ.choose)).val = _
      have hc : htZ.choose = p := by
        apply Subtype.ext
        funext a
        have h1 := congrFun htZ.choose_spec.1 (R.canon a)
        have h2 := congrFun hp1 a
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
        simp only [Function.comp_apply, Sum.map_inl] at h2
        rw [h1, h2]
      rw [hc, hp2]
      rfl
  have heq := IntegrationTCVF.Section3.OrdinaryRVProjectionLaws.dim_eq laws ⟨e, hgraph⟩
  unfold RVDimLT
  rw [heq]
  exact RVDimLT.mono O hdim hZ'B

end PointSign

/-! ### The tensors of a matched slice of residue degree zero -/

section ZeroSlices

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] [IsStrictOrderedModule F (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  {J JG JS : Language} [J.Structure K] [J.Structure (Residue O)] [JG.Structure O.ValueGroupˣ]
  [JS.Structure (SignedValueGroup O)] {P : F → RV0 O → RV0 O}
  {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  {G : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance zsAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance zsSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

local notation "M₀" => canonicalStructure (L := J) O hO.out P

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  [IsStrictOrderedModule F (Additive O.ValueGroupˣ)] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
/-- In degree zero, two nonempty residue sets with the volume form `1` have the same class. -/
theorem cls_res_eq_of_degree_zero {r r' : ℕ} (hr : r = 0) (hr' : r' = 0)
    {U : Set (Fin r → RV0 O)} {V : Set (Fin r' → RV0 O)} (hU : isRVSet M₀ S U)
    (hV : isRVSet M₀ S V) (hUpos : ∀ x ∈ U, ∀ i, x i ∈ positiveResidues)
    (hVpos : ∀ x ∈ V, ∀ i, x i ∈ positiveResidues) (hUne : U.Nonempty) (hVne : V.Nonempty) :
    (muGammaRES M₀ S).cls (posResObj U hU hUpos (fun _ => 1) (isRVSet_unitForm hU)) =
      (muGammaRES M₀ S).cls (posResObj V hV hVpos (fun _ => 1) (isRVSet_unitForm hV)) := by
  subst hr hr'
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨y, hy⟩ := hVne
  have huv : U = V := by
    ext z
    have h1 : z = x := Subsingleton.elim _ _
    have h2 : z = y := Subsingleton.elim _ _
    subst h1
    exact ⟨fun _ => h2 ▸ hy, fun _ => hx⟩
  subst huv
  rfl

variable (interpret : SignedInterpretation (J := JG) (H := JS) (G : Set (Additive O.ValueGroupˣ)) A)
  (affine : HasSignedAffinePartitions (JG := JG) (JS := JS) G A)
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RealizesAffineAvoidance G (fun _ D => (G : Set (Additive O.ValueGroupˣ)).Definable JG D))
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
  {Tg : Type*} [Semiring Tg]
  (res : (muGammaRES (canonicalStructure (L := J) O hO.out P) S).Semiring →+* Tg)
  (val : (muGamma (J := JS) A F).Semiring →+* Tg)
  {k : ℕ} {X Y : MuGammaRVObject (canonicalStructure (L := J) O hO.out P) S k}
  {X' : Set (Fin X.arity → RV0 O)} {Y' : Set (Fin Y.arity → RV0 O)}

include interpret affine hmul laws sat agrees units clamp powers base qe pd in
/-- **A matched slice of residue degree zero of two covers of an isomorphism gives two weighted
subrectangles with the same tensor.** -/
theorem slice_tens_eq_zero (Φ : X.Hom Y)
    (hΦ : ∀ x : X.carrier, x.val ∈ X' ↔ (Φ.toEquiv x).val ∈ Y')
    (C : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) X X')
    (D : WCover (v := v) (G := G) (JG := JG) (JS := JS) (A := A) Y Y')
    (i : Fin C.n) (j : Fin D.n) (hm0 : (C.family i).m = 0)
    (q : MatchingSlice (Fin (C.family i).r → Additive O.ValueGroupˣ)
      (Fin (D.family j).r → Additive O.ValueGroupˣ) (Fin (C.family i).m → Residue O)
      (Fin (D.family j).m → Residue O))
    (height : (C.family i).r = (D.family j).r)
    (dv : (G : Set (Additive O.ValueGroupˣ)).Definable JG (pairedSet q.values))
    (dr : isRVSet M₀ S (residueGraphCode q.residues))
    (slice : ∀ a b, (a, b) ∈ q.values → ∀ u w, (u, w) ∈ q.residues ↔
      ((a, b), u, w) ∈ labelMatching C.family pull (linearValueSection v hv s hs) D.family
        (coverMap Φ hΦ C D) i j) :
    ∃ (left : Subrectangle (C.family i)) (right : Subrectangle (D.family j)),
      ((C.rect i).sub interpret left).tens interpret hv hs res val =
        ((D.rect j).sub interpret right).tens interpret hv hs res val ∧
      (∀ u a, (u.val, a.val) ∈ left.labels ↔ ∃ w b, withinSlice C.family D.family i j q u a w b) ∧
      (∀ w b, (w.val, b.val) ∈ right.labels ↔ ∃ u a, withinSlice C.family D.family i j q u a w b) := by
  classical
  have hm0' : (D.family j).m = 0 := by
    have h1 := (C.family i).degree
    have h2 := (D.family j).degree
    omega
  obtain ⟨⟨a₀, b₀⟩, h₀⟩ := q.values_nonempty
  obtain ⟨⟨u₀, w₀⟩, r₀⟩ := q.residues_nonempty
  have actual (u w) (h : (u, w) ∈ q.residues) :=
    matched_residues_in_units C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j a₀ b₀ u w
      ((slice _ _ h₀ _ _).mp h)
  have inside (a b) (h : (a, b) ∈ q.values) :=
    matched_values_in_domains C.family pull hv s hs D.family (coverMap Φ hΦ C D) i j a b u₀ w₀
      ((slice _ _ h _ _).mp r₀)
  have eA := unitSet_match_projection hv s hs (C.family i).units {u | ∃ w, (u, w) ∈ q.residues}
    (fun x ⟨w, hw⟩ => (actual x w hw).1)
  have eB := unitSet_match_projection hv s hs (D.family j).units {w | ∃ u, (u, w) ∈ q.residues}
    (fun x ⟨u, hu⟩ => (actual u x hu).2)
  have iso := residueGraph_equivalent q.residues dr q.residueMap q.residue_graph
  rw [← eA, ← eB] at iso
  have hu := rv_equivalent_target_definable iso.symm
  have hw := rv_equivalent_target_definable iso
  obtain ⟨l, hl, el⟩ := (actual u₀ w₀ r₀).1
  obtain ⟨rr, hrr, err⟩ := (actual u₀ w₀ r₀).2
  let left : Subrectangle (C.family i) := ⟨_, _, hu, matchedDomain_definable dv,
    Set.inter_subset_left, fun _ ⟨⟨a, b⟩, h, e⟩ => e ▸ (inside a b h).1⟩
  let right : Subrectangle (D.family j) := ⟨_, _, hw, matchedRange_definable dv,
    Set.inter_subset_left, fun _ ⟨⟨a, b⟩, h, e⟩ => e ▸ (inside a b h).2⟩
  refine ⟨left, right, ?_, ?_, ?_⟩
  rotate_left
  · intro u a
    constructor
    · rintro ⟨⟨_, w, hw⟩, ⟨⟨a', b⟩, h, e⟩⟩
      have ab : (a.val, b) ∈ q.values := (show a' = a.val from e) ▸ h
      obtain ⟨r, hr, eq⟩ := (actual _ w hw).2
      exact ⟨⟨r, hr⟩, ⟨b, (inside _ _ ab).2⟩, ab, eq.symm ▸ hw⟩
    · rintro ⟨w, b, h, r⟩
      exact ⟨⟨u.property, _, r⟩, ⟨_, h, rfl⟩⟩
  · intro w b
    constructor
    · rintro ⟨⟨_, u, hu⟩, ⟨⟨a, b'⟩, h, e⟩⟩
      have ab : (a, b.val) ∈ q.values := (show b' = b.val from e) ▸ h
      obtain ⟨r, hr, eq⟩ := (actual u _ hu).1
      exact ⟨⟨r, hr⟩, ⟨a, (inside _ _ ab).1⟩, ab, eq.symm ▸ hu⟩
    · rintro ⟨u, a, h, r⟩
      exact ⟨⟨w.property, _, r⟩, ⟨_, h, rfl⟩⟩
  unfold WRect.tens
  have hres_eq : (muGammaRES M₀ S).cls (((C.rect i).sub interpret left).unitObj hv hs) =
      (muGammaRES M₀ S).cls (((D.rect j).sub interpret right).unitObj hv hs) := by
    refine cls_res_eq_of_degree_zero hm0 hm0' hu hw
      (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i)
      (fun _ hx i => unitSet_mem_positiveResidues hv hs hx i) ?_ ?_
    · refine ⟨_, l, ⟨hl, w₀, ?_⟩, rfl⟩
      change (kernelResidue v ∘ l, w₀) ∈ q.residues
      rw [el]
      exact r₀
    · refine ⟨_, rr, ⟨hrr, u₀, ?_⟩, rfl⟩
      change (u₀, kernelResidue v ∘ rr) ∈ q.residues
      rw [err]
      exact r₀
  rw [hres_eq]
  congr 2
  have hweight := slice_weight hv hs pull Φ hΦ C D i j q slice
  have hEpos : ∀ y ∈ signedSet (Prod.snd '' q.values), ∀ t, (y t).1 = 1 := by
    rintro _ ⟨b, -, rfl⟩ t
    rfl
  obtain ⟨Bset, hBdef, hBdim, hB⟩ := Φ.generic
  have huw : (kernelResidue v ∘ l, kernelResidue v ∘ rr) ∈ q.residues := by
    rw [el, err]
    exact r₀
  refine transfer_generic_cast hmul interpret affine height
    (signedSet_definable interpret (matchedDomain_definable dv))
    (signedSet_definable interpret (matchedRange_definable dv))
    (fun x => (C.rect i).form x.val) (fun y => (D.rect j).form y.val)
    ((C.rect i).sub interpret left).form_def ((D.rect j).sub interpret right).form_def
    (signedValueEquiv q.values q.valueMap)
    (signedValueEquiv_graph interpret dv q.valueMap q.value_graph) hEpos hweight ?_
  intro Q hQ hQD M δ haff hbad
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  have _ : OrderTopology (Additive O.ValueGroupˣ) := ⟨rfl⟩
  have _ : DenselyOrdered (Additive O.ValueGroupˣ) := inferInstanceAs (DenselyOrdered O.ValueGroupˣ)
  have _ : Nontrivial (Additive O.ValueGroupˣ) := inferInstanceAs (Nontrivial O.ValueGroupˣ)
  set bad := Q ∩ {α | ∃ x : signedSet (Prod.fst '' q.values), x.val = α ∧
    (C.rect i).form x.val ≠ (D.rect j).form (signedValueEquiv q.values q.valueMap x).val *
      ((∏ t, x.val t)⁻¹ * ∏ t, (signedValueEquiv q.values q.valueMap x).val t) *
      ((if 0 < M.val.det then 1 else -1 : SignTypeˣ), 1)} with hbad_def
  have hbadU : (G : Set (Additive O.ValueGroupˣ)).Definable JG
      (signInsert (V := Additive O.ValueGroupˣ) (fun _ => (1 : SignTypeˣ)) ⁻¹' bad) :=
    (interpret bad).mp hbad (fun _ => 1)
  have hind : ¬∃ a ∈ signInsert (V := Additive O.ValueGroupˣ) (fun _ => (1 : SignTypeˣ)) ⁻¹' bad,
      LinearIndependent F (G.mkQ ∘ a) := by
    rintro ⟨a, ha, hind⟩
    obtain ⟨hαQ, x₀, hx₀, hne⟩ := ha
    obtain ⟨γ, ⟨⟨a'', b'⟩, hab', rfl⟩, hγ⟩ := hQD hαQ
    have hγa : a'' = a := comp_positiveValueLabel_injective hγ
    subst hγa
    let aD : {a // ∃ b, (a, b) ∈ q.values} := ⟨a'', b', hab'⟩
    have hx₀D : x₀ = signedFst q.values aD := Subtype.ext (hx₀.trans hγ.symm)
    subst hx₀D
    rw [signedValueEquiv_signedFst] at hne
    set b := (q.valueMap aD).val with hb_def
    have hab : (a'', b) ∈ q.values := (q.value_graph aD (q.valueMap aD)).mpr rfl
    have haff' : ∀ r', b (finCongr height r') = ∑ c, M.val r' c • a'' c + (δ r').val := by
      intro r'
      have h := haff (signedFst q.values aD) hαQ r'
      rw [signedValueEquiv_signedFst] at h
      exact h
    have haV : a'' ∈ (C.family i).values := (inside a'' b hab).1
    have hbV : b ∈ (D.family j).values := (inside a'' b hab).2
    -- a point over `a''` where `Φ` has a Jacobian
    have hgood : ∃ (x : Fin (C.family i).r → Additive (PositiveRV O))
        (hxv : v ∘ x ∈ (C.family i).values), v ∘ x = a'' ∧
        (C.point (pack C.family pull ⟨⟨i, ⟨l, hl⟩⟩, ⟨x, hxv⟩⟩)).val ∉ Bset := by
      by_contra hall
      push Not at hall
      let πc := (C.rect i).valueEquiv hm0
      have hopen := isOpen_valueFiber (O := O) (fun α => (a'' (πc α)).toMul)
      have hne' := valueFiber_nonempty hv hs (a'' ∘ πc)
      have hsub : {t : Fin k → RV0 O | ∀ α, IsPositiveRV O (t α) ∧
          unsignedValue O (t α) = (((a'' (πc α)).toMul : O.ValueGroupˣ) : O.ValueGroup)} ⊆
          {t : Fin k → RV0 O | ∃ p : (C.rect i).rect.points, p.val ∘ (C.rect i).canon.symm = t ∧
            ((C.chart i).toFun p).val ∈ Bset} := by
        intro t ht
        choose y hy using fun α => exists_positiveRV_of_positive O (ht α).1
        let x : Fin (C.family i).r → Additive (PositiveRV O) :=
          fun c => Additive.ofMul (y (πc.symm c))
        have hxa : v ∘ x = a'' := funext fun c => by
          change v (Additive.ofMul (y (πc.symm c))) = a'' c
          rw [hv, toMul_ofMul]
          have h1 : (positiveValueMap O (y (πc.symm c)) : O.ValueGroup) =
              (((a'' c).toMul : O.ValueGroupˣ) : O.ValueGroup) := by
            rw [positiveValueMap_coe, hy, (ht _).2, Equiv.apply_symm_apply]
          rw [Units.val_inj.mp h1]
          rfl
        have hxv : v ∘ x ∈ (C.family i).values := hxa ▸ haV
        refine ⟨(pack C.family pull ⟨⟨i, ⟨l, hl⟩⟩, ⟨x, hxv⟩⟩).2, ?_, hall x hxv hxa⟩
        rw [WRect.comp_canon_symm _ hm0]
        funext α
        change positiveRVToRV0 O (y (πc.symm (πc α))) = t α
        rw [Equiv.symm_apply_apply, hy]
      have hZ := interior_chart_preimage_eq_empty laws (C.chart i) hBdef hBdim
      have hmem := interior_maximal hsub hopen hne'
      rw [hZ] at hmem
      exact hmem
    obtain ⟨x, hxv, hxa, hpt⟩ := hgood
    have key := slice_signed_point hv hs pull g agrees units clamp powers base qe pd Φ hΦ C D i j
      hm0 height q slice hB M δ a'' b hab haff' hind l hl rr hrr huw x hxa hxv hbV hpt
    exact hne key
  have hint := interior_eq_empty_of_no_independent G sat hbadU hind
  apply eq_empty_of_forall_notMem
  intro α hα
  obtain ⟨γ, -, rfl⟩ := hQD (@interior_subset _
    (@Pi.topologicalSpace (Fin (C.family i).r) _ fun _ => gammaTopology O) bad _ hα).1
  have hopen0 := @isOpen_interior _
    (@Pi.topologicalSpace (Fin (C.family i).r) _ fun _ => gammaTopology O) bad
  have hopen := @IsOpen.preimage _ _
    (@Pi.topologicalSpace (Fin (C.family i).r) _ fun _ => Preorder.topology (Additive O.ValueGroupˣ))
    (@Pi.topologicalSpace (Fin (C.family i).r) _ fun _ => gammaTopology O) _
    (continuous_signInsert (O := O) (fun _ => (1 : SignTypeˣ))) _ hopen0
  have hsub : (fun z : Fin (C.family i).r → Additive O.ValueGroupˣ =>
      (signInsert (V := Additive O.ValueGroupˣ) (fun _ => (1 : SignTypeˣ)) z :
        Fin (C.family i).r → SignedValueGroup O)) ⁻¹'
      @interior _ (@Pi.topologicalSpace (Fin (C.family i).r) _ fun _ => gammaTopology O) bad ⊆
      signInsert (V := Additive O.ValueGroupˣ) (fun _ => (1 : SignTypeˣ)) ⁻¹' bad := fun z hz =>
    @interior_subset _ (@Pi.topologicalSpace (Fin (C.family i).r) _ fun _ => gammaTopology O)
      bad _ hz
  have hmem : γ ∈ interior (signInsert (V := Additive O.ValueGroupˣ) (fun _ => (1 : SignTypeˣ)) ⁻¹'
      bad) :=
    interior_maximal hsub hopen hα
  rw [hint] at hmem
  exact hmem

end ZeroSlices

end IntegrationTCVF.Section3
