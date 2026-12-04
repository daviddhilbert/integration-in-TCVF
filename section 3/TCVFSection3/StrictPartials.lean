module

public import TCVFSection3.CurveDerivatives

/-!
# Strict partial derivatives

The `VF`-Jacobian of Definition 3.4 is the determinant of the partial derivatives
(`HasVFJacobianAt`); partial derivatives alone do not compose. A map `f : kⁿ → kᵐ` has *strict
partial derivatives* `D` at `b` (`HasStrictPartialsAt`) when the difference quotients in each
coordinate direction converge to the entries of `D` uniformly near `b`:
`|f(p with p_i := u) - f(p) - D_{ji}(u - p_i)| ≤ ε |u - p_i|` for `p` near `b` and `u` near `p_i`.
This is a first-order condition. It gives

* an estimate of the increment of `f` near `b` by `D`, adding up the coordinate increments
  (`HasStrictPartialsAt.sum_estimate`), hence continuity at `b`
  (`HasStrictPartialsAt.continuousAt`);
* the chain rule along every curve that is differentiable at the point
  (`HasStrictPartialsAt.hasOrderDerivativeAt_curve`), in particular the partial derivatives
  (`HasStrictPartialsAt.hasOrderDerivativeAt_partial`);
* invariance under changing `f` off a neighbourhood of `b` (`HasStrictPartialsAt.congr_nhds`).

A definable map with continuous partial derivatives on an open set (`OrderJetOn`) has strict
partial derivatives at each point of the set, when definable functions of one variable satisfy
the mean value theorem (`OrderJetOn.hasStrictPartialsAt`, from `HasPureUnaryCalculus`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 FirstOrder FirstOrder.Language Set Filter
open scoped Topology

variable {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/-- **Strict partial derivatives** `D` of `f` at `b`: uniformly for `p` near `b`, the increment of
`f` when the coordinate `i` of `p` moves to `u` is `D_{ji}(u - p_i)` up to `ε |u - p_i|`. -/
@[expose]
def HasStrictPartialsAt {n m : ℕ} (f : (Fin n → k) → Fin m → k) (b : Fin n → k)
    (D : Matrix (Fin m) (Fin n) k) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ p : Fin n → k, (∀ c, |p c - b c| < δ) → ∀ (i : Fin n) (u : k),
    |u - p i| < δ → ∀ j, |f (Function.update p i u) j - f p j - D j i * (u - p i)| ≤ ε * |u - p i|

variable {n m : ℕ} {f g : (Fin n → k) → Fin m → k} {b : Fin n → k} {D : Matrix (Fin m) (Fin n) k}

/-- The point that agrees with `y` in the coordinates below `l` and with `b` elsewhere. -/
private def pathPoint (b y : Fin n → k) (l : ℕ) : Fin n → k :=
  fun c => if (c : ℕ) < l then y c else b c

omit [Field k] [LinearOrder k] [IsStrictOrderedRing k] in
private theorem pathPoint_zero (b y : Fin n → k) : pathPoint b y 0 = b :=
  funext fun c => by simp [pathPoint]

omit [Field k] [LinearOrder k] [IsStrictOrderedRing k] in
private theorem pathPoint_n (b y : Fin n → k) : pathPoint b y n = y :=
  funext fun c => by simp [pathPoint, c.isLt]

omit [Field k] [LinearOrder k] [IsStrictOrderedRing k] in
private theorem pathPoint_succ (b y : Fin n → k) (i : Fin n) :
    pathPoint b y (i + 1) = Function.update (pathPoint b y i) i (y i) := by
  funext c
  by_cases hc : c = i
  · subst hc
    simp [pathPoint]
  · rw [Function.update_of_ne hc]
    have : (c : ℕ) ≠ i := fun h' => hc (Fin.ext h')
    simp only [pathPoint]
    by_cases hcl : (c : ℕ) < i
    · simp [hcl, show (c : ℕ) < i + 1 by omega]
    · simp [hcl, show ¬ (c : ℕ) < i + 1 by omega]

omit [Field k] [LinearOrder k] [IsStrictOrderedRing k] in
private theorem pathPoint_self (b y : Fin n → k) (i : Fin n) : pathPoint b y i i = b i := by
  simp [pathPoint]

private theorem abs_pathPoint_sub (b y : Fin n → k) {δ : k} (hδ : 0 < δ)
    (hy : ∀ c, |y c - b c| < δ) (l : ℕ) (c : Fin n) : |pathPoint b y l c - b c| < δ := by
  by_cases hcl : (c : ℕ) < l
  · simpa [pathPoint, hcl] using hy c
  · simp [pathPoint, hcl, hδ]

/-- **The increment estimate**: near `b`, `f(y) - f(b)` is `D (y - b)` up to `ε Σ |y_i - b_i|`,
adding up the increments along the coordinates. -/
theorem HasStrictPartialsAt.sum_estimate (hf : HasStrictPartialsAt f b D) {ε : k} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Fin n → k, (∀ c, |y c - b c| < δ) → ∀ j,
      |f y j - f b j - ∑ i, D j i * (y i - b i)| ≤ ε * ∑ i, |y i - b i| := by
  classical
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun y hy j => ?_⟩
  have hstep (i : Fin n) : |f (pathPoint b y (i + 1)) j - f (pathPoint b y i) j -
      D j i * (y i - b i)| ≤ ε * |y i - b i| := by
    have h := H (pathPoint b y i) (abs_pathPoint_sub b y hδ hy i) i (y i)
      (by rw [pathPoint_self]; exact hy i) j
    rwa [← pathPoint_succ, pathPoint_self] at h
  have hsum : f y j - f b j = ∑ i : Fin n, (f (pathPoint b y (i + 1)) j - f (pathPoint b y i) j) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => f (pathPoint b y (l + 1)) j - f (pathPoint b y l) j) n,
      Finset.sum_range_sub (fun l => f (pathPoint b y l) j) n, pathPoint_n, pathPoint_zero]
  rw [hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hstep i)

variable [TopologicalSpace k] [OrderTopology k]

/-- A map with strict partial derivatives is continuous at the point. -/
theorem HasStrictPartialsAt.continuousAt (hf : HasStrictPartialsAt f b D) : ContinuousAt f b := by
  refine continuousAt_pi.mpr fun j => ?_
  obtain ⟨δ, hδ, H⟩ := hf.sum_estimate one_pos
  set B : k := ∑ i, (|D j i| + 1) + 1 with hBdef
  have hB : 0 < B := by
    have : 0 ≤ ∑ i, (|D j i| + 1) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  rw [ContinuousAt, (nhds_basis_Ioo_pos (f b j)).tendsto_right_iff]
  intro ε hε
  set η : k := min δ (ε / B) with hηdef
  have hη : 0 < η := lt_min hδ (by positivity)
  have hbox : Set.pi univ (fun c => Ioo (b c - η) (b c + η)) ∈ 𝓝 b :=
    set_pi_mem_nhds finite_univ fun c _ => Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hbox] with y hy
  have hy' (c : Fin n) : |y c - b c| < η := by
    have := hy c (mem_univ _)
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  have hest := H y (fun c => lt_of_lt_of_le (hy' c) (min_le_left _ _)) j
  have hlin : |∑ i, D j i * (y i - b i)| ≤ ∑ i, |D j i| * η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy' i).le (abs_nonneg _)
  have hsumy : ∑ i, |y i - b i| ≤ ∑ _i : Fin n, η :=
    Finset.sum_le_sum fun i _ => (hy' i).le
  have htot : |f y j - f b j| ≤ (∑ i, (|D j i| + 1)) * η := by
    have h1 := abs_sub_abs_le_abs_sub (f y j - f b j) (∑ i, D j i * (y i - b i))
    have e : (∑ i, (|D j i| + 1)) * η = ∑ i, |D j i| * η + ∑ _i : Fin n, η := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith [hlin, hsumy]
  have hηB : (∑ i, (|D j i| + 1)) * η < ε := by
    have h1 : η ≤ ε / B := min_le_right _ _
    have h2 : (∑ i, (|D j i| + 1)) * η ≤ (∑ i, (|D j i| + 1)) * (ε / B) :=
      mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun i _ => by positivity)
    have h3 : (∑ i, (|D j i| + 1)) * (ε / B) < B * (ε / B) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h4 : B * (ε / B) = ε := by field_simp
    linarith
  have := lt_of_le_of_lt htot hηB
  rw [abs_lt] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

omit [TopologicalSpace k] [OrderTopology k] in
/-- **The chain rule along a curve**: if `f` has strict partial derivatives `D` at `γ a` and `γ`
is differentiable at `a`, then `f ∘ γ` is differentiable at `a` with derivative `D γ'(a)`. -/
theorem HasStrictPartialsAt.hasOrderDerivativeAt_curve (hf : HasStrictPartialsAt f b D)
    {γ : k → Fin n → k} {a : k} (hγa : γ a = b) {γ' : Fin n → k}
    (hγ : ∀ i, HasOrderDerivativeAt (fun s => γ s i) a (γ' i)) (j : Fin m) :
    HasOrderDerivativeAt (fun s => f (γ s) j) a (∑ i, D j i * γ' i) := by
  classical
  set C : k := ∑ i, |γ' i| + 1 with hCdef
  set B : k := ∑ i, |D j i| + 1 with hBdef
  have hC : 0 < C := by
    have : 0 ≤ ∑ i, |γ' i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hB : 0 < B := by
    have : 0 ≤ ∑ i, |D j i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hCi (i : Fin n) : |γ' i| + 1 ≤ C := by
    have := Finset.single_le_sum (fun c _ => abs_nonneg (γ' c)) (Finset.mem_univ i)
    linarith
  rw [IntegrationTCVF.Section2.hasOrderDerivativeAt_iff]
  intro ε hε
  have hn1 : (0 : k) < (n : k) + 1 := by positivity
  set ε₁ : k := ε / (4 * ((n : k) + 1) * C) with hε₁def
  set ε₂ : k := min 1 (ε / (4 * B)) with hε₂def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := lt_min one_pos (by positivity)
  obtain ⟨δ₁, hδ₁, hest⟩ := hf.sum_estimate hε₁
  -- the curve stays near `b` and its difference quotients are `ε₂`-close
  have hcurve : ∀ i, ∃ η > 0, ∀ h : k, h ≠ 0 → |h| < η →
      |(γ (a + h) i - b i) / h - γ' i| < ε₂ ∧ |γ (a + h) i - b i| < δ₁ := by
    intro i
    obtain ⟨η₁, hη₁, H₁⟩ := IntegrationTCVF.Section2.hasOrderDerivativeAt_iff.mp (hγ i) ε₂ hε₂
    obtain ⟨η₂, hη₂, H₂⟩ := orderDerivative_abs_sub_le (hγ i)
    have hci : 0 < |γ' i| + 1 := by positivity
    refine ⟨min (min η₁ η₂) (δ₁ / (|γ' i| + 1)), lt_min (lt_min hη₁ hη₂) (by positivity),
      fun h hh hlt => ⟨?_, ?_⟩⟩
    · have := H₁ h hh (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _)))
      simpa [hγa] using this
    · have h2 := H₂ h hh (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _)))
      have h3 : |h| < δ₁ / (|γ' i| + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
      rw [lt_div_iff₀ hci] at h3
      have : |γ (a + h) i - γ a i| < δ₁ := by nlinarith [abs_nonneg h]
      simpa [hγa] using this
  obtain ⟨η, hη, hη'⟩ := exists_pos_forall_fin
    (P := fun i η => ∀ h : k, h ≠ 0 → |h| < η →
      |(γ (a + h) i - b i) / h - γ' i| < ε₂ ∧ |γ (a + h) i - b i| < δ₁)
    (fun i η η' _ hle H h hh hlt => H h hh (lt_of_lt_of_le hlt hle)) hcurve
  refine ⟨η, hη, fun h hh hlt => ?_⟩
  set Δ : Fin n → k := fun i => γ (a + h) i - b i with hΔdef
  have hΔ (i : Fin n) := hη' i h hh hlt
  have hh0 : 0 < |h| := abs_pos.mpr hh
  have hE := hest (γ (a + h)) (fun c => (hΔ c).2) j
  rw [hγa]
  set R : k := f (γ (a + h)) j - f b j - ∑ i, D j i * Δ i with hRdef
  have hR : |R / h| ≤ ε₁ * ∑ i, |Δ i / h| := by
    have e : ∑ i, |Δ i / h| = (∑ i, |Δ i|) / |h| := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => abs_div _ _
    rw [e, abs_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hE hh0.le
  have hq (i : Fin n) : |Δ i / h| ≤ C := by
    have := abs_sub_abs_le_abs_sub (Δ i / h) (γ' i)
    have h2 : |Δ i / h - γ' i| < ε₂ := (hΔ i).1
    have h3 : ε₂ ≤ 1 := min_le_left _ _
    linarith [hCi i]
  have hsplit : (f (γ (a + h)) j - f b j) / h - ∑ i, D j i * γ' i =
      R / h + ∑ i, D j i * (Δ i / h - γ' i) := by
    have e1 : ∑ i, D j i * (Δ i / h - γ' i) = (∑ i, D j i * Δ i) / h - ∑ i, D j i * γ' i := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hRdef]
    ring
  rw [hsplit]
  have h1 : |R / h| ≤ ε / 4 := by
    have hs : ∑ i, |Δ i / h| ≤ n * C := by
      calc ∑ i, |Δ i / h| ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => hq i
        _ = n * C := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ε₁ * ((n : k) * C) = ε / 4 * ((n : k) / ((n : k) + 1)) := by
      rw [hε₁def]
      field_simp
    have hle : (n : k) / ((n : k) + 1) ≤ 1 := by
      rw [div_le_one hn1]
      linarith
    calc |R / h| ≤ ε₁ * ∑ i, |Δ i / h| := hR
      _ ≤ ε₁ * (n * C) := mul_le_mul_of_nonneg_left hs hε₁.le
      _ ≤ ε / 4 := by rw [this]; nlinarith
  have h2 : |∑ i, D j i * (Δ i / h - γ' i)| ≤ ε / 4 := by
    calc |∑ i, D j i * (Δ i / h - γ' i)| ≤ ∑ i, |D j i| * ε₂ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hΔ i).1.le (abs_nonneg _)
      _ = ε₂ * ∑ i, |D j i| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ε / (4 * B) * B := by
          refine mul_le_mul (min_le_right _ _) (by linarith) (Finset.sum_nonneg fun i _ =>
            abs_nonneg _) (by positivity)
      _ = ε / 4 := by field_simp
  calc |R / h + ∑ i, D j i * (Δ i / h - γ' i)| ≤ |R / h| + |∑ i, D j i * (Δ i / h - γ' i)| :=
        abs_add_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
    _ < ε := by linarith

omit [TopologicalSpace k] [OrderTopology k] in
/-- Strict partial derivatives are partial derivatives. -/
theorem HasStrictPartialsAt.hasOrderDerivativeAt_partial (hf : HasStrictPartialsAt f b D)
    (i : Fin n) (j : Fin m) :
    HasOrderDerivativeAt (fun r => f (Function.update b i r) j) (b i) (D j i) := by
  classical
  have h := hf.hasOrderDerivativeAt_curve (γ := fun r => Function.update b i r) (a := b i)
    (Function.update_eq_self i b) (γ' := Pi.single i 1) (fun l => ?_) j
  · simpa [Pi.single_apply] using h
  · by_cases hl : l = i
    · subst hl
      simpa using hasOrderDerivativeAt_id (b l)
    · simpa [Function.update_of_ne hl, Pi.single_apply, hl] using hasOrderDerivativeAt_const (b l) (b i)

omit [TopologicalSpace k] [OrderTopology k] in
/-- Strict partial derivatives only depend on the map near the point. -/
theorem HasStrictPartialsAt.congr_nhds (hf : HasStrictPartialsAt f b D) {η : k} (hη : 0 < η)
    (hfg : ∀ y : Fin n → k, (∀ c, |y c - b c| < η) → f y = g y) : HasStrictPartialsAt g b D := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨min δ (η / 2), lt_min hδ (by positivity), fun p hp i u hu j => ?_⟩
  have hp' (c : Fin n) : |p c - b c| < η := by
    have := lt_of_lt_of_le (hp c) (min_le_right _ _)
    linarith
  have hpu (c : Fin n) : |Function.update p i u c - b c| < η := by
    by_cases hc : c = i
    · subst hc
      rw [Function.update_self]
      have h1 := lt_of_lt_of_le hu (min_le_right _ _)
      have h2 := lt_of_lt_of_le (hp c) (min_le_right _ _)
      calc |u - b c| = |(u - p c) + (p c - b c)| := by ring_nf
        _ ≤ |u - p c| + |p c - b c| := abs_add_le _ _
        _ < η := by linarith
    · rw [Function.update_of_ne hc]
      exact hp' c
  rw [← hfg p hp', ← hfg _ hpu]
  exact H p (fun c => lt_of_lt_of_le (hp c) (min_le_left _ _)) i u
    (lt_of_lt_of_le hu (min_le_left _ _)) j

/-- **A definable `C¹` map has strict partial derivatives**, when the definable functions of one
variable satisfy the mean value theorem: the increment along a coordinate is the partial
derivative at an intermediate point, which is close to the partial derivative at `b` by
continuity. -/
theorem OrderJetOn.hasStrictPartialsAt {L : Language} [L.Structure k]
    (pure : HasPureUnaryCalculus (K := k) L) (hf : (univ : Set k).DefinableMap L f)
    {V : Set (Fin n → k)} (hV : IsOpen V) {p : ℕ} (hp : 1 ≤ p) (J : OrderJetOn f p V)
    (hb : b ∈ V) : HasStrictPartialsAt f b (Matrix.of fun j i => J.entry [i] b j) := by
  classical
  intro ε hε
  -- a box around `b` inside `V` on which all partials are `ε`-close to their values at `b`
  have hnhds : V ∩ ⋂ i, ⋂ j, {y | |J.entry [i] y j - J.entry [i] b j| < ε} ∈ 𝓝 b := by
    refine Filter.inter_mem (hV.mem_nhds hb) (Filter.iInter_mem.mpr fun i =>
      Filter.iInter_mem.mpr fun j => ?_)
    have hcont : ContinuousAt (fun y => J.entry [i] y j) b :=
      ((continuous_apply j).continuousAt).comp
        ((J.continuous [i] (by simpa using hp)).continuousAt (hV.mem_nhds hb))
    have hopen : {z : k | |z - J.entry [i] b j| < ε} ∈ 𝓝 (J.entry [i] b j) := by
      have : Ioo (J.entry [i] b j - ε) (J.entry [i] b j + ε) ∈ 𝓝 (J.entry [i] b j) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      refine Filter.mem_of_superset this fun z hz => ?_
      rw [mem_ofPred_eq, abs_lt]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact hcont hopen
  obtain ⟨δ₀, hδ₀, hbox⟩ := exists_box_subset hnhds
  refine ⟨δ₀ / 2, by positivity, fun q hq i u hu j => ?_⟩
  -- every point of the segment from `q_i` to `u` keeps `q` in the box
  have hseg (t : k) (ht : |t - q i| < δ₀ / 2) :
      Function.update q i t ∈ V ∧ |J.entry [i] (Function.update q i t) j - J.entry [i] b j| < ε := by
    have hmem := hbox (Function.update q i t) fun c => by
      by_cases hc : c = i
      · subst hc
        rw [Function.update_self]
        calc |t - b c| = |(t - q c) + (q c - b c)| := by ring_nf
          _ ≤ |t - q c| + |q c - b c| := abs_add_le _ _
          _ < δ₀ := by linarith [hq c]
      · rw [Function.update_of_ne hc]
        linarith [hq c]
    exact ⟨hmem.1, mem_iInter.mp (mem_iInter.mp hmem.2 i) j⟩
  let g : k → k := fun t => f (Function.update q i t) j
  have hgdef : (univ : Set k).DefinableFun L (fun a : Fin 1 → k => g (a 0)) :=
    definableFun_slice hf q i j
  have hderiv (t : k) (ht : |t - q i| < δ₀ / 2) :
      HasOrderDerivativeAt g t (J.entry [i] (Function.update q i t) j) := by
    have h0 := J.derivative [] (by simp; omega) _ (hseg t ht).1 i j
    rw [J.base] at h0
    simp only [Function.update_idem, Function.update_self] at h0
    exact h0
  have hgq : g (q i) = f q j := by simp only [g, Function.update_eq_self]
  rw [← hgq]
  rw [Matrix.of_apply]
  change |g u - g (q i) - J.entry [i] b j * (u - q i)| ≤ ε * |u - q i|
  -- the mean value theorem on the segment
  have hmv : ∃ d, g u - g (q i) = (u - q i) * d ∧ |d - J.entry [i] b j| ≤ ε := by
    rcases lt_trichotomy (q i) u with hlt | heq | hgt
    · obtain ⟨c, hc, d, hd, hmv⟩ := (pure g hgdef).2 (q i) u hlt fun t ht => by
        refine ⟨_, hderiv t ?_⟩
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, (abs_lt.mp hu).2]
      have hcbox : |c - q i| < δ₀ / 2 := by
        rw [abs_lt]
        constructor <;> linarith [hc.1, hc.2, (abs_lt.mp hu).2]
      refine ⟨d, hmv, ?_⟩
      rw [hd.unique (hderiv c hcbox)]
      exact (hseg c hcbox).2.le
    · exact ⟨J.entry [i] b j, by rw [heq, sub_self, sub_self, zero_mul], by simp [hε.le]⟩
    · obtain ⟨c, hc, d, hd, hmv⟩ := (pure g hgdef).2 u (q i) hgt fun t ht => by
        refine ⟨_, hderiv t ?_⟩
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, (abs_lt.mp hu).1]
      have hcbox : |c - q i| < δ₀ / 2 := by
        rw [abs_lt]
        constructor <;> linarith [hc.1, hc.2, (abs_lt.mp hu).1]
      refine ⟨d, by linarith [hmv], ?_⟩
      rw [hd.unique (hderiv c hcbox)]
      exact (hseg c hcbox).2.le
  obtain ⟨d, hd, hdD⟩ := hmv
  have e : g u - g (q i) - J.entry [i] b j * (u - q i) = (u - q i) * (d - J.entry [i] b j) := by
    rw [hd]
    ring
  rw [e, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hdD (abs_nonneg _)

end IntegrationTCVF.Section3
