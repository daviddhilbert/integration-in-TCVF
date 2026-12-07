module

public import TCVFSection3.DifferentiablePieces
import all Section2.ResidueTopology

/-!
# Calculus of normalized derivatives

At a tuple of nonzero leading terms, the normalized chart identifies the neighbourhood filter
of the residue tuple `1` with that of the tuple in `RV`. A normalized derivative gives continuity
in the chart and, when the value has nonzero coordinates, continuity in `RV`.

Normalized derivatives and partial derivatives depend only on the map near the point. The
normalized derivative of a composition is the product of the derivative matrices, and the
identity has derivative `1`. Uniqueness of the normalized partials then gives the matrix
identity for a local left inverse.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 Set Filter Topology
open scoped Matrix

set_option backward.isDefEq.respectTransparency false

section General

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {O : ValuationSubring K} [hO : Fact (IsOrderConvex O)]

/-- The order of `RV` (first paper, `rvLinearOrder`). -/
@[instance_reducible]
local instance ncRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

local instance ncRVOrderTopology : OrderTopology (RV0 O) := ⟨rfl⟩

local instance ncResidueOrderTopology : OrderTopology (Residue O) := ⟨rfl⟩

variable {n m p : ℕ} {u : Fin n → RV0 O}
  {φ φ' : (Fin n → RV0 O) → Fin m → RV0 O}
  {D D' : Matrix (Fin m) (Fin n) (Residue O)}

/-! ### Neighbourhoods in the normalized chart -/

/-- The normalized chart maps the residue neighbourhood filter at `1` onto that at `u`. -/
private theorem map_normalizedChart_nhds (hu : ∀ i, u i ≠ 0) :
    map (normalizedChart O u) (𝓝 1) = 𝓝 u := by
  let A := ∀ i : Fin n, nonzeroSignRegion (X := Residue O) true
  let w : A := fun _ => ⟨1, by exact one_pos⟩
  let incl (s : A) : Fin n → Residue O := fun i => (s i).val
  let emb (s : A) : Fin n → RV0 O := fun i => residueRV O (s i).val
  have hincl : IsOpenEmbedding incl :=
    IsOpenEmbedding.piMap fun _ => (nonzeroSignRegion_open true).isOpenEmbedding_subtypeVal
  have hemb : IsOpenEmbedding emb :=
    IsOpenEmbedding.piMap fun _ => residueRV_signed_isOpenEmbedding O true
  have heq : normalizedChart O u ∘ incl = (rvDivHomeomorph u hu).symm ∘ emb := by
    funext s i
    exact mul_comm (G := RV0 O) _ _
  have hchart : IsOpenEmbedding (normalizedChart O u ∘ incl) :=
    heq ▸ (rvDivHomeomorph u hu).symm.isOpenEmbedding.comp hemb
  change map (normalizedChart O u) (𝓝 (incl w)) = 𝓝 u
  rw [← hincl.map_nhds_eq w, Filter.map_map, hchart.map_nhds_eq w]
  exact congrArg nhds (normalizedChart_one O u)

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The normalized map has value `1` at `1` when the value of the original map is nonzero
in every coordinate. -/
private theorem normalizedMap_one (hv : ∀ i, φ u i ≠ 0) : normalizedMap φ u 1 = 1 := by
  funext i
  simp only [normalizedMap, normalizedChart_one, div_self (G₀ := RV0 O) (hv i),
    rvResidue_one', Pi.one_apply]

/-! ### Estimates in residue coordinates -/

/-- A linear combination of increments bounded by `t` is bounded by the sum of the absolute
values of the coefficients times `t`. -/
private theorem abs_sum_mul_le {d x : Fin n → Residue O} {t : Residue O}
    (hx : ∀ j, |x j| ≤ t) : |∑ j, d j * x j| ≤ (∑ j, |d j|) * t := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/-- One positive radius works for all the coordinates in the derivative estimate. -/
private theorem normalizedDerivative_uniform (h : HasNormalizedDerivative φ u D)
    {ε : Residue O} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : Residue O) (s : Fin n → Residue O), 0 ≤ t → t < δ →
      (∀ j, |s j - 1| ≤ t) → ∀ i,
        |normalizedMap φ u s i - normalizedMap φ u 1 i - ∑ j, D i j * (s j - 1)| ≤ ε * t := by
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_fin
    (P := fun i δ => ∀ (t : Residue O) (s : Fin n → Residue O), 0 ≤ t → t < δ →
      (∀ j, |s j - 1| ≤ t) →
        |normalizedMap φ u s i - normalizedMap φ u 1 i - ∑ j, D i j * (s j - 1)| ≤ ε * t)
    (fun _ _ _ _ hle H t s ht htd hs => H t s ht (htd.trans_le hle) hs) (fun i => h i ε hε)
  exact ⟨δ, hδ, fun t s ht htd hs i => H i t s ht htd hs⟩

/-- An error bounded by `t` in the derivative estimate bounds the increment by the absolute
row sum plus one, times `t`. -/
private theorem normalizedMap_sub_le {s : Fin n → Residue O} {t : Residue O} {i : Fin m}
    (hs : ∀ j, |s j - 1| ≤ t)
    (herr : |normalizedMap φ u s i - normalizedMap φ u 1 i - ∑ j, D i j * (s j - 1)| ≤ t) :
    |normalizedMap φ u s i - normalizedMap φ u 1 i| ≤ ((∑ j, |D i j|) + 1) * t := by
  have hlin := abs_sum_mul_le (d := D i) hs
  have h := abs_sub_abs_le_abs_sub (normalizedMap φ u s i - normalizedMap φ u 1 i)
    (∑ j, D i j * (s j - 1))
  rw [add_mul, one_mul]
  linarith

/-- A normalized derivative gives continuity of the normalized map at `1`. -/
private theorem continuousAt_normalizedMap (h : HasNormalizedDerivative φ u D) :
    ContinuousAt (normalizedMap φ u) 1 := by
  refine continuousAt_pi.mpr fun i => ?_
  obtain ⟨δ, hδ, H⟩ := h i 1 one_pos
  let C : Residue O := (∑ j, |D i j|) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  rw [ContinuousAt, (nhds_basis_Ioo_pos (normalizedMap φ u 1 i)).tendsto_right_iff]
  intro ε hε
  obtain ⟨η, hη, hsmall⟩ := exists_pos_mul_lt hε C
  let t := min η (δ / 2)
  have ht : 0 < t := lt_min hη (by positivity)
  have htd : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have htC : C * t < ε :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans_lt hsmall
  have hbox : Set.pi univ (fun _ : Fin n => Ioo (1 - t) (1 + t)) ∈ 𝓝 (1 : Fin n → Residue O) :=
    set_pi_mem_nhds finite_univ fun j _ =>
      Ioo_mem_nhds (by simp [ht]) (by simp [ht])
  filter_upwards [hbox] with s hs
  have hs' (j : Fin n) : |s j - 1| ≤ t := by
    have hj := hs j (mem_univ j)
    rw [abs_le]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hb := normalizedMap_sub_le hs' (by simpa only [one_mul] using H t s ht.le htd hs')
  have habs := abs_lt.mp (hb.trans_lt htC)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Near `1` the normalized values recover the original values in the target chart. -/
private theorem normalizedChart_normalizedMap_eventuallyEq (h : HasNormalizedDerivative φ u D)
    (hv : ∀ i, φ u i ≠ 0) :
    normalizedChart O (φ u) ∘ normalizedMap φ u =ᶠ[𝓝 1] φ ∘ normalizedChart O u := by
  have hlim := (continuousAt_normalizedMap h).tendsto
  rw [normalizedMap_one hv] at hlim
  have hnear : ∀ᶠ s in 𝓝 1, ∀ i, normalizedMap φ u s i ≠ 0 :=
    Filter.eventually_all.mpr fun i =>
      (hlim.apply_nhds i).eventually_ne (by simp)
  filter_upwards [hnear] with s hs
  funext i
  have hr : φ (normalizedChart O u s) i / φ u i ∈ range (residueRV O) := by
    by_contra hnot
    exact hs i (rvResidue_eq_zero_of_not_mem_range O hnot)
  change φ u i * residueRV O (rvResidue O (φ (normalizedChart O u s) i / φ u i)) =
    φ (normalizedChart O u s) i
  rw [residueRV_rvResidue_of_mem_range O hr, mul_comm (G := RV0 O)]
  exact div_mul_cancel₀ (G₀ := RV0 O) _ (hv i)

/-! ### Continuity, locality and the identity -/

/-- A map with a normalized derivative is continuous at a point where the source and target
coordinates are nonzero. -/
theorem HasNormalizedDerivative.continuousAt (h : HasNormalizedDerivative φ u D)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, φ u i ≠ 0) : ContinuousAt φ u := by
  change Tendsto φ (𝓝 u) (𝓝 (φ u))
  rw [← map_normalizedChart_nhds hu, tendsto_map'_iff]
  have hlim := (continuousAt_normalizedMap h).tendsto
  rw [normalizedMap_one hv] at hlim
  exact ((tendsto_normalizedChart hv).comp hlim).congr'
    (normalizedChart_normalizedMap_eventuallyEq h hv)

/-- Maps that agree near `u` have the same normalized maps near `1`. -/
private theorem normalizedMap_eventuallyEq (hu : ∀ i, u i ≠ 0) (heq : φ =ᶠ[𝓝 u] φ') :
    normalizedMap φ u =ᶠ[𝓝 1] normalizedMap φ' u := by
  filter_upwards [(tendsto_normalizedChart hu).eventually heq] with s hs
  funext i
  simp only [normalizedMap, hs, heq.self_of_nhds]

/-- The normalized derivative is invariant under changing the map away from a neighbourhood
of the point. -/
theorem HasNormalizedDerivative.congr_of_eventuallyEq (h : HasNormalizedDerivative φ u D)
    (hu : ∀ i, u i ≠ 0) (heq : φ =ᶠ[𝓝 u] φ') : HasNormalizedDerivative φ' u D := by
  have hnorm := normalizedMap_eventuallyEq hu heq
  obtain ⟨η, hη, Hη⟩ := exists_box_subset hnorm
  intro i ε hε
  obtain ⟨δ, hδ, H⟩ := h i ε hε
  refine ⟨min δ η, lt_min hδ hη, fun t s ht hsmall hs => ?_⟩
  have hsmall' := lt_min_iff.mp hsmall
  have hval : normalizedMap φ u s = normalizedMap φ' u s :=
    Hη s fun j => (hs j).trans_lt hsmall'.2
  rw [← hval, ← hnorm.self_of_nhds]
  exact H t s ht hsmall'.1 hs

/-- The normalized partial derivatives are invariant under changing the map away from a
neighbourhood of the point. -/
theorem HasNormalizedPartials.congr_of_eventuallyEq (h : HasNormalizedPartials O φ u D)
    (hu : ∀ i, u i ≠ 0) (heq : φ =ᶠ[𝓝 u] φ') : HasNormalizedPartials O φ' u D := by
  intro i j
  have hup : Tendsto (fun s : Residue O => Function.update (1 : Fin n → Residue O) j s)
      (𝓝 1) (𝓝 1) := by
    simpa using
      (continuous_const.update j continuous_id :
        Continuous (fun s : Residue O => Function.update (1 : Fin n → Residue O) j s)).tendsto 1
  have hnorm := hup.eventually (normalizedMap_eventuallyEq hu heq)
  apply IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mp
  apply (IntegrationTCVF.Section2.hasOrderDerivAt_iff_hasOrderDerivativeAt.mpr (h i j)).congr_of_eventuallyEq
  filter_upwards [hnorm] with s hs
  exact congrFun hs i

/-- The identity has normalized derivative `1` at a tuple of nonzero leading terms. -/
theorem hasNormalizedDerivative_id (hu : ∀ i, u i ≠ 0) :
    HasNormalizedDerivative id u (1 : Matrix (Fin n) (Fin n) (Residue O)) := by
  have hid (s : Fin n → Residue O) (i : Fin n) : normalizedMap id u s i = s i :=
    rvResidue_mul_residueRV_div O (hu i) (s i)
  intro i ε hε
  refine ⟨1, one_pos, fun t s ht _ _ => ?_⟩
  have hsum : ∑ j, (1 : Matrix (Fin n) (Fin n) (Residue O)) i j * (s j - 1) = s i - 1 :=
    congrFun (Matrix.one_mulVec (fun j : Fin n => s j - 1)) i
  rw [hid, hid, Pi.one_apply, hsum, sub_self, abs_zero]
  exact mul_nonneg hε.le ht

/-! ### Composition and left inverses -/

/-- The normalized derivative of a composition is the product of the
normalized derivative matrices at the corresponding points. -/
theorem HasNormalizedDerivative.comp {ψ : (Fin m → RV0 O) → Fin p → RV0 O}
    {E : Matrix (Fin p) (Fin m) (Residue O)} (hψ : HasNormalizedDerivative ψ (φ u) E)
    (hφ : HasNormalizedDerivative φ u D) (_hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, φ u i ≠ 0) (hw : ∀ i, ψ (φ u) i ≠ 0) :
    HasNormalizedDerivative (ψ ∘ φ) u (E * D) := by
  let f := normalizedMap φ u
  let g := normalizedMap ψ (φ u)
  let q := normalizedMap (ψ ∘ φ) u
  have hf₁ : f 1 = 1 := normalizedMap_one hv
  have hg₁ : g 1 = 1 := normalizedMap_one hw
  have hq₁ : q 1 = 1 := normalizedMap_one hw
  have heq : q =ᶠ[𝓝 1] g ∘ f := by
    filter_upwards [normalizedChart_normalizedMap_eventuallyEq hφ hv] with s hs
    funext i
    change rvResidue O (ψ (φ (normalizedChart O u s)) i / ψ (φ u) i) =
      rvResidue O (ψ (normalizedChart O (φ u) (f s)) i / ψ (φ u) i)
    exact congrArg (fun x => rvResidue O (ψ x i / ψ (φ u) i)) hs.symm
  obtain ⟨δq, hδq, Hq⟩ := exists_box_subset heq
  intro i ε hε
  let B : Residue O := (∑ j, |E i j|) + 1
  let C : Residue O := (∑ j, ((∑ k, |D j k|) + 1)) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  have hrow (j : Fin m) : 0 ≤ (∑ k, |D j k|) + 1 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hrow j) one_pos
  let a := min 1 (ε / (2 * B))
  have ha : 0 < a := lt_min one_pos (by positivity)
  obtain ⟨δf, hδf, Hf⟩ := normalizedDerivative_uniform hφ ha
  obtain ⟨δg, hδg, Hg⟩ := hψ i (ε / (2 * C)) (by positivity)
  refine ⟨min δq (min δf (δg / C)), lt_min hδq (lt_min hδf (by positivity)),
    fun t s ht hsmall hs => ?_⟩
  obtain ⟨htq, hsmall⟩ := lt_min_iff.mp hsmall
  obtain ⟨htf, htg⟩ := lt_min_iff.mp hsmall
  have hqs : q s = g (f s) := Hq s fun j => (hs j).trans_lt htq
  have hfrem (j : Fin m) : |f s j - 1 - ∑ k, D j k * (s k - 1)| ≤ a * t := by
    simpa only [f, hf₁, Pi.one_apply] using Hf t s ht htf hs j
  have hfbox (j : Fin m) : |f s j - 1| ≤ C * t := by
    have herr : |normalizedMap φ u s j - normalizedMap φ u 1 j -
        ∑ k, D j k * (s k - 1)| ≤ t := by
      have hle : a * t ≤ 1 * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht
      simpa only [f, hf₁, Pi.one_apply, one_mul] using (hfrem j).trans hle
    have hle : (∑ k, |D j k|) + 1 ≤ C :=
      (Finset.single_le_sum (fun l _ => hrow l) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right zero_le_one)
    simpa only [f, hf₁, Pi.one_apply] using
      (normalizedMap_sub_le hs herr).trans (mul_le_mul_of_nonneg_right hle ht)
  have hgsmall : C * t < δg := by
    rw [mul_comm C t]
    exact (lt_div_iff₀ hC).mp htg
  have hgrem : |g (f s) i - g 1 i - ∑ j, E i j * (f s j - 1)| ≤ ε / 2 * t := by
    have heq' : ε / (2 * C) * (C * t) = ε / 2 * t := by field_simp
    rw [← heq']
    exact Hg (C * t) (f s) (mul_nonneg hC.le ht) hgsmall hfbox
  have hlin : |∑ j, E i j * (f s j - 1 - ∑ k, D j k * (s k - 1))| ≤ ε / 2 * t := by
    refine (abs_sum_mul_le (d := E i) hfrem).trans ?_
    have hsum : (∑ j, |E i j|) ≤ B := le_add_of_nonneg_right zero_le_one
    have ha' : a ≤ ε / (2 * B) := min_le_right _ _
    calc
      (∑ j, |E i j|) * (a * t) ≤ B * (a * t) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg ha.le ht)
      _ ≤ B * (ε / (2 * B) * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' ht) hB.le
      _ = ε / 2 * t := by field_simp
  have hmatrix : (∑ j, E i j * ∑ k, D j k * (s k - 1)) =
      ∑ k, (E * D) i k * (s k - 1) :=
    congrFun (Matrix.mulVec_mulVec (fun k => s k - 1) E D) i
  have hsplit : g (f s) i - g 1 i - ∑ k, (E * D) i k * (s k - 1) =
      (g (f s) i - g 1 i - ∑ j, E i j * (f s j - 1)) +
      ∑ j, E i j * (f s j - 1 - ∑ k, D j k * (s k - 1)) := by
    rw [← hmatrix]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  change |q s i - q 1 i - ∑ k, (E * D) i k * (s k - 1)| ≤ ε * t
  rw [hqs, hq₁, ← hg₁, hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hgrem hlin).trans_eq (by ring))

/-- The matrix of normalized partial derivatives is unique. -/
theorem HasNormalizedPartials.unique (h : HasNormalizedPartials O φ u D)
    (h' : HasNormalizedPartials O φ u D') : D = D' := by
  ext i j
  exact (h i j).unique (h' i j)

/-- If `ψ` is a left inverse of `φ` near `u`, its normalized derivative is a left inverse
of the normalized derivative of `φ` at `u`. -/
theorem HasNormalizedDerivative.mul_eq_one_of_leftInverse
    {φ ψ : (Fin n → RV0 O) → Fin n → RV0 O} {D E : Matrix (Fin n) (Fin n) (Residue O)}
    (hφ : HasNormalizedDerivative φ u D) (hψ : HasNormalizedDerivative ψ (φ u) E)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, φ u i ≠ 0) (heq : ψ ∘ φ =ᶠ[𝓝 u] id) :
    E * D = 1 := by
  have hw : ∀ i, ψ (φ u) i ≠ 0 := fun i => by
    have hval : (ψ ∘ φ) u = u := heq.self_of_nhds
    change (ψ ∘ φ) u i ≠ 0
    rw [hval]
    exact hu i
  have h := (hψ.comp hφ hu hv hw).congr_of_eventuallyEq hu heq
  exact h.hasNormalizedPartials.unique (hasNormalizedDerivative_id hu).hasNormalizedPartials

end General

end IntegrationTCVF.Section3
