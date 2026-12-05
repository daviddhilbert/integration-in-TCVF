module

public import TCVFSection4.ResidueDifferential
public import TCVFSection4.GammaLevels
public import TCVFSection3.ResidueCurves
import all Section2.Residue
import all Section3.TorsorRegularity
import all Section2.TorsorDerivative
import all Section5.FiniteTests

/-!
# Lemma 4.20 · `VF`-Jacobians of lifts

For sets `U ⊆ RV^k` with the identity labels (the paper's simplification):

* `jacobianBadSet U R Fs`: the `u ∈ U` such that, at some `a ∈ u♯`, `Fs` has no `VF`-Jacobian `J`
  with `R u (rv J)`; `isRVSet_jacobianBadSet`: it is definable when `R` is;
* `exists_chartPoint`: the chart of the proof (the first paper's Corollary 3.32 in the charts
  `y ↦ c y`, `z ↦ z / F♯(c)` around a point where `Φ` is continuous);
* `lemma_4_20`: if `Fs` `rv`-contracts to `Φ` on `U♯` and `R` (never satisfied by `0`) holds for the
  `RV`-Jacobian of `Φ` outside a set of `RV`-dimension less than `k`, the bad set has
  `RV`-dimension less than `k`; `RV`-dimension less than `k` in `RV^k` is empty interior;
* `MuRVObject.ofSet`, `MuRVObject.Hom.lift_jacobian`: the case `R u r : ω(u) = σ(F u) · r` for a
  morphism of `μRV[k]` with the identity labels, i.e. `rv(jcb_VF F♯(a)) = jcb_RV F(u)`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4


open IntegrationTCVF.Section3 IntegrationTCVF.Section4 GeneralizedEuler.Section2
  GeneralizedEuler.Section3 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
  Filter Topology

universe u

section Algebra

variable {R : Type*} [Field R]

/-- Row and column scaling of a determinant. -/
theorem det_scale {k : ℕ} (d c : Fin k → R) (X : Matrix (Fin k) (Fin k) R) :
    (Matrix.of fun i j => d i / c j * X i j).det = (∏ i, d i) * (∏ j, c j)⁻¹ * X.det := by
  have h : (Matrix.of fun i j => d i / c j * X i j) =
      Matrix.diagonal d * X * Matrix.diagonal (fun j => (c j)⁻¹) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
    ring
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_inv_distrib]
  ring

end Algebra

section VF

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The partial derivatives of `Fs` at `a = c · b` from those of the normalized map
`f(y) = Fs(c · y) / d` at `b`. -/
theorem hasOrderDerivativeAt_partial_of_normalized {k : ℕ} (Fs : (Fin k → K) → Fin k → K)
    (c d b : Fin k → K) (hc : ∀ j, c j ≠ 0) (hd : ∀ i, d i ≠ 0) (i j : Fin k) {X : K}
    (hX : HasOrderDerivativeAt
      (fun y => Fs (fun l => c l * Function.update b j y l) i / d i) (b j) X) :
    HasOrderDerivativeAt (fun r => Fs (Function.update (fun l => c l * b l) j r) i)
      (c j * b j) (d i / c j * X) := by
  have h := hX.affine_change (c j) (d i) 0 0 (hc j) (hd i)
  simp only [zero_add, sub_zero] at h
  convert h using 1
  funext r
  have e : (fun l => c l * Function.update b j (r / c j) l) =
      Function.update (fun l => c l * b l) j r := by
    funext l
    by_cases hl : l = j
    · subst hl
      simp only [Function.update_self]
      field_simp [hc l]
    · simp only [Function.update_of_ne hl]
  rw [e]
  field_simp [hd i]

end VF

section Residue

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [TopologicalSpace R]
  [OrderTopology R]

omit [TopologicalSpace R] [OrderTopology R] in
/-- A normalized derivative at `1` gives the ordinary derivative: if `s ↦ G(x s)/G(x)` has
derivative `D` at `1`, then `G` has derivative `G(x)/x · D` at `x`. -/
theorem hasOrderDerivativeAt_of_normalized {G : R → R} {x D : R} (hx : x ≠ 0) (hG : G x ≠ 0)
    (h : HasOrderDerivativeAt (fun s => G (x * s) / G x) 1 D) :
    HasOrderDerivativeAt G x (G x / x * D) := by
  have h' := h.affine_change x (G x) 0 0 hx hG
  simp only [zero_add, sub_zero, mul_one] at h'
  convert h' using 1
  funext z
  rw [mul_div_cancel₀ z hx]
  field_simp [hG]

end Residue

section RV

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-- An element whose leading term is a residue `r` is integral, with residue `r`. -/
theorem exists_mem_of_rv_eq_residueRV {x : K} {r : Residue O} (h : rv O x = residueRV O r) :
    ∃ hx : x ∈ O, IsLocalRing.residue O ⟨x, hx⟩ = r := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨hx0, hxy⟩ := (rv_eq_residueRV_residue_iff O x y).mp h
  have hxO : x ∈ O := by
    rcases hx0 with rfl | hv
    · exact O.zero_mem
    · exact (O.valuation_le_one_iff x).mp hv.le
  refine ⟨hxO, ?_⟩
  rw [residue_eq_iff_valuation_sub_lt_one]
  exact (O.mem_nonunits_iff).mp hxy

end RV

section RVAlg

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-- **The final computation of Lemma 4.20.** With `u₁ = u₀ x₁`, `v₁ = v₀ g(x₁)`, `rv(c) = u₀`,
`rv(d) = v₀`, and integral partials `X` of the normalized lift whose residues are
`g_i(x₁)/x₁_j · D_ij`, the leading term of the Jacobian `det(d_i/c_j X_ij)` of the lift is the
`RV`-Jacobian `(Π u₁)⁻¹ Π v₁ · det D`. -/
theorem rv_det_eq_rvJacobian {k : ℕ} (u₀ v₀ : Fin k → RV0 O) (x₁ gx : Fin k → Residue O)
    (c d : Fin k → K) (hc : ∀ i, rv O (c i) = u₀ i) (hd : ∀ i, rv O (d i) = v₀ i)
    (X : Matrix (Fin k) (Fin k) O) (D : Matrix (Fin k) (Fin k) (Residue O))
    (hX : ∀ i j, IsLocalRing.residue O (X i j) = gx i / x₁ j * D i j)
    (hx : ∀ j, x₁ j ≠ 0) (hg : ∀ i, gx i ≠ 0) (hD : D.det ≠ 0) :
    rv O (Matrix.of fun i j => d i / c j * (X i j : K)).det =
      rvJacobian O (fun i => u₀ i * residueRV O (x₁ i)) (fun i => v₀ i * residueRV O (gx i))
        D.det := by
  -- the residue of `det X`
  have hres : IsLocalRing.residue O X.det = (∏ i, gx i) * (∏ j, x₁ j)⁻¹ * D.det := by
    rw [RingHom.map_det, ← det_scale]
    congr 1
    ext i j
    exact hX i j
  have hres0 : IsLocalRing.residue O X.det ≠ 0 := by
    rw [hres]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hg i)
      (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hx j))) hD
  have hdetK : (Matrix.of fun i j => (X i j : K)).det = (X.det : K) := by
    rw [show (X.det : K) = O.subtype X.det from rfl, RingHom.map_det]
    rfl
  have hsc := det_scale d c (Matrix.of fun i j => (X i j : K))
  simp only [Matrix.of_apply] at hsc
  rw [hsc, hdetK, map_mul, map_mul, map_inv₀, map_prod, map_prod,
    ← residueRV_residue_of_ne_zero O _ hres0, hres, residueRV_mul, residueRV_mul, residueRV_inv]
  simp only [hc, hd]
  have e1 : residueRV O (∏ i, gx i) = ∏ i, residueRV O (gx i) :=
    map_prod (residueRVMonoidHom O) _ _
  have e2 : residueRV O (∏ i, x₁ i) = ∏ i, residueRV O (x₁ i) :=
    map_prod (residueRVMonoidHom O) _ _
  rw [e1, e2, rvJacobian, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [mul_inv_rev (∏ x, u₀ x) (∏ x, residueRV O (x₁ x))]
  generalize (∏ x, u₀ x) = A
  generalize (∏ x, v₀ x) = B
  generalize (∏ x, residueRV O (x₁ x)) = C
  generalize (∏ x, residueRV O (gx x)) = G
  generalize residueRV O D.det = Z
  rw [mul_comm B A⁻¹, mul_assoc A⁻¹ B, mul_comm C⁻¹ A⁻¹, mul_assoc A⁻¹ C⁻¹, mul_assoc A⁻¹]
  congr 1
  rw [mul_comm G C⁻¹, mul_assoc C⁻¹ G Z, mul_assoc C⁻¹ (B * G) Z, mul_assoc B G Z, ← mul_assoc B,
    mul_comm B C⁻¹, mul_assoc]

end RVAlg

section RVAlg2

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-- `a / c` is a unit with residue `x` when `rv(a) = rv(c) · x`. -/
theorem div_mem_of_rv_eq {a c : K} {x : Residue O} (hc : c ≠ 0)
    (ha : rv O a = rv O c * residueRV O x) :
    ∃ h : a / c ∈ O, IsLocalRing.residue O ⟨a / c, h⟩ = x := by
  refine exists_mem_of_rv_eq_residueRV ?_
  rw [map_div₀, ha]
  exact rv_mul_div_cancel_left O ((map_ne_zero (rv O)).mpr hc) _

/-- The chart: the normalized chart at `u₁ = u₀ x₁` is the chart at `u₀`. -/
theorem normalizedChart_torChart {k : ℕ} (u₀ : Fin k → RV0 O) (x₁ : Fin k → Residue O) (j : Fin k)
    (s : Residue O) :
    normalizedChart O (torChart O u₀ x₁) (Function.update 1 j s) =
      torChart O u₀ (Function.update x₁ j (x₁ j * s)) := by
  funext l
  simp only [normalizedChart, torChart]
  by_cases hl : l = j
  · subst hl
    simp only [Function.update_self, residueRV_mul]
    exact mul_assoc (u₀ l) (residueRV O (x₁ l)) (residueRV O s)
  · simp only [Function.update_of_ne hl, Pi.one_apply, residueRV_one]
    exact mul_one (u₀ l * residueRV O (x₁ l))

/-- An `RV`-element with the unsigned value of a nonzero `R`, divided by `R`, is a residue. -/
theorem div_mem_range_residueRV {P R : RV0 O} (hR : R ≠ 0)
    (h : unsignedValue O P = unsignedValue O R) : P / R ∈ range (residueRV O) := by
  rw [GeneralizedEuler.Section2.range_residueRV O]
  right
  rw [map_div₀ (G₀ := RV0 O) (G₀' := O.ValueGroup) (unsignedValue O), h]
  exact div_self ((map_ne_zero (G₀ := RV0 O) (M₀' := O.ValueGroup) (unsignedValue O)).mpr hR)

/-- `rvResidue(P/Q) = rvResidue(P/R) / rvResidue(Q/R)` for `P`, `Q` with the
unsigned value of `R`. -/
theorem rvResidue_div_eq {P Q R : RV0 O} (hR : R ≠ 0)
    (hP : unsignedValue O P = unsignedValue O R) (hQR : unsignedValue O Q = unsignedValue O R) :
    rvResidue O (P / Q) = rvResidue O (P / R) / rvResidue O (Q / R) := by
  have e₁ := residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV hR hP)
  have e₂ := residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV hR hQR)
  have e : P / Q = (P / R) / (Q / R) :=
    (div_div_div_cancel_right₀ (G₀ := RV0 O) hR P Q).symm
  rw [e, ← e₁, ← e₂, ← residueRV_div, rvResidue_residueRV, e₁, e₂]


end RVAlg2

section Reduces

variable {K : Type*} [Field K] {O : ValuationSubring K}

/-- **The normalized lift reduces to the residue map (`ReducesOn`)**: the normalized lift
`f_i(y) = Fs(c · y)_i / Fs(c)_i`
`res`-contracts on `W♯` to `g_i(x) = rvResidue(Φ(u₀ x)_i / Φ(u₀)_i)`. -/
theorem reducesOn_normalized {k : ℕ} {U : Set (Fin k → RV0 O)}
    (Φ : (Fin k → RV0 O) → Fin k → RV0 O) (Fs : (Fin k → K) → Fin k → K)
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a))
    {u₀ : Fin k → RV0 O} (hu₀U : u₀ ∈ U) (hΦu₀ : ∀ i, Φ u₀ i ≠ 0)
    {c : Fin k → K} (hc : rv O ∘ c = u₀)
    {W : Set (Fin k → Residue O)} (hWnz : ∀ x ∈ W, ∀ i, x i ≠ 0)
    (hWU : ∀ x ∈ W, torChart O u₀ x ∈ U)
    (hval : ∀ x ∈ W, ∀ i, unsignedValue O (Φ (torChart O u₀ x) i) = unsignedValue O (Φ u₀ i))
    (g : Fin k → (Fin k → Residue O) → Residue O)
    (hgW : ∀ i, ∀ x ∈ W, g i x = rvResidue O (Φ (torChart O u₀ x) i / Φ u₀ i)) (i : Fin k) :
    ReducesOn O W (fun y => Fs (fun l => c l * y l) i / Fs c i) (g i) := by
  intro a ha
  set x := IsLocalRing.residue O ∘ a with hx
  -- `c · a` lies over `u₀ x`
  have hca : rv O ∘ (fun l => c l * (a l : K)) = torChart O u₀ x := by
    funext l
    simp only [Function.comp_apply, torChart, map_mul]
    rw [← residueRV_residue_of_ne_zero O (a l) (hWnz x ha l), ← congrFun hc l]
    rfl
  have h1 := hlift _ (hca ▸ hWU x ha)
  have h2 := hlift c (hc ▸ hu₀U)
  rw [hca] at h1
  rw [hc] at h2
  have hrv : rv O (Fs (fun l => c l * (a l : K)) i / Fs c i) = residueRV O (g i x) := by
    rw [map_div₀, show rv O (Fs (fun l => c l * (a l : K)) i) = Φ (torChart O u₀ x) i from
      congrFun h1 i, show rv O (Fs c i) = Φ u₀ i from congrFun h2 i, hgW i x ha,
      residueRV_rvResidue_of_mem_range O (div_mem_range_residueRV (hΦu₀ i) (hval x ha i))]
  obtain ⟨hmem, hres⟩ := exists_mem_of_rv_eq_residueRV hrv
  exact ⟨⟨_, hmem⟩, rfl, hres⟩


end Reduces

section ResidueContraction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvResidue_div_ne_zero {P R : RV0 O} (hR : R ≠ 0) (hP0 : P ≠ 0)
    (h : unsignedValue O P = unsignedValue O R) : rvResidue O (P / R) ≠ 0 :=
  fun hz => div_ne_zero (G₀ := RV0 O) hP0 hR
    ((GeneralizedEuler.Section2.residueRV_rvResidue_of_mem_range O
      (Section4.div_mem_range_residueRV hR h)).symm.trans
        ((congrArg (residueRV O) hz).trans (residueRV_zero O)))

/-- **Partial derivatives of the residue contraction**: the partial derivatives of `g`, with
`g_i(x) = rvResidue(Φ(u₀ x)_i / Φ(u₀)_i)` on `W`, at `x₁` from the normalized partial derivatives
`D` of `Φ` at `u₁ = u₀ x₁` (through a local function `φ` that agrees with `Φ` near `u₁` along the
coordinate lines). -/
theorem orderPartial_contraction {k : ℕ} (u₀ : Fin k → RV0 O)
    (Φ φ : (Fin k → RV0 O) → Fin k → RV0 O) (W : Set (Fin k → Residue O)) (hWo : IsOpen W)
    (hWnz : ∀ x ∈ W, ∀ i, x i ≠ 0) {i j : Fin k}
    (hval : ∀ x ∈ W, unsignedValue O (Φ (torChart O u₀ x) i) = unsignedValue O (Φ u₀ i))
    (hΦ0 : ∀ x ∈ W, Φ (torChart O u₀ x) i ≠ 0) (hΦu₀ : Φ u₀ i ≠ 0)
    (g : (Fin k → Residue O) → Residue O)
    (hgW : ∀ x ∈ W, g x = rvResidue O (Φ (torChart O u₀ x) i / Φ u₀ i))
    {x₁ : Fin k → Residue O} (hx₁ : x₁ ∈ W)
    (hloc : ∀ᶠ s in 𝓝 (1 : Residue O),
      φ (normalizedChart O (torChart O u₀ x₁) (Function.update 1 j s)) i =
        Φ (normalizedChart O (torChart O u₀ x₁) (Function.update 1 j s)) i)
    (hφu : φ (torChart O u₀ x₁) i = Φ (torChart O u₀ x₁) i)
    {D : Residue O}
    (hpart : HasOrderDerivativeAt (fun s : Residue O => rvResidue O
      (φ (normalizedChart O (torChart O u₀ x₁) (Function.update 1 j s)) i /
        φ (torChart O u₀ x₁) i)) 1 D) :
    orderPartial j g x₁ = g x₁ / x₁ j * D := by
  have hg0 : g x₁ ≠ 0 := (hgW x₁ hx₁).symm ▸
    rvResidue_div_ne_zero hΦu₀ (hΦ0 x₁ hx₁) (hval x₁ hx₁)
  -- the curve `s ↦ x₁` with the coordinate `j` multiplied by `s` stays in `W` near `1`
  have hcurve : ∀ᶠ s in 𝓝 (1 : Residue O), Function.update x₁ j (x₁ j * s) ∈ W := by
    have hc : Continuous fun s : Residue O => Function.update x₁ j (x₁ j * s) :=
      continuous_const.update j (continuous_const.mul continuous_id)
    have h1 : Function.update x₁ j (x₁ j * 1) = x₁ := by rw [mul_one, Function.update_eq_self]
    exact hc.continuousAt.preimage_mem_nhds (h1.symm ▸ hWo.mem_nhds hx₁)
  -- near `1`, the normalized coordinate function is `s ↦ g(x₁ with x₁_j s)/g(x₁)`
  have heq : ∀ᶠ s in 𝓝 (1 : Residue O),
      rvResidue O (φ (normalizedChart O (torChart O u₀ x₁) (Function.update 1 j s)) i /
        φ (torChart O u₀ x₁) i) = g (Function.update x₁ j (x₁ j * s)) / g x₁ := by
    filter_upwards [hloc, hcurve] with s hs hsW
    rw [hs, hφu, normalizedChart_torChart, hgW x₁ hx₁, hgW _ hsW]
    exact rvResidue_div_eq hΦu₀ (hval _ hsW) (hval x₁ hx₁)
  have hder := IntegrationTCVF.Section3.hasOrderDerivativeAt_congr_nhds hpart heq
  have hx : Function.update x₁ j (x₁ j) = x₁ := Function.update_eq_self j x₁
  have hG := hasOrderDerivativeAt_of_normalized (G := fun z => g (Function.update x₁ j z))
    (x := x₁ j) (D := D) (hWnz x₁ hx₁ j) (by rw [hx]; exact hg0) (by rw [hx]; exact hder)
  rw [orderPartial_eq_of_derivative hG, hx]


end ResidueContraction

section LocalFunction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- **The local function agrees with `Φ` near `u₁`** (the input `hloc` of
`orderPartial_contraction`): at a point of the
interior of `U` where `Φ` is continuous, a local function of the graph of `Φ` is `Φ` on a
neighbourhood, in particular along the normalized coordinate curves. -/
theorem localFunction_eq_eventually {k : ℕ} {U : Set (Fin k → RV0 O)}
    (Φ φ : (Fin k → RV0 O) → Fin k → RV0 O) {u₁ : Fin k → RV0 O} (hu₁ : u₁ ∈ interior U)
    (hnz : ∀ i, u₁ i ≠ 0) (hcont : ContinuousAt Φ u₁)
    (hloc : IsLocalFunctionAt O (range fun x : U => (x.val, Φ x.val)) u₁ (Φ u₁) φ) (j : Fin k) :
    (∀ᶠ s in 𝓝 (1 : Residue O),
      φ (normalizedChart O u₁ (Function.update 1 j s)) =
        Φ (normalizedChart O u₁ (Function.update 1 j s))) ∧ φ u₁ = Φ u₁ := by
  obtain ⟨U₀, V₀, hU₀, hV₀, huU₀, hvV₀, -, hiff⟩ := hloc
  have hmem : ∀ x ∈ U₀, x ∈ U → Φ x ∈ V₀ → φ x = Φ x := fun x hx hxU hΦx =>
    ((hiff x hx (Φ x) hΦx).mp ⟨⟨x, hxU⟩, rfl⟩).symm
  -- the normalized coordinate curve through `u₁`
  have hupd : Function.update (1 : Fin k → Residue O) j 1 = 1 := by
    funext l
    by_cases h : l = j
    · subst h
      simp
    · simp [h]
  have hγ : ContinuousAt (fun s : Residue O => normalizedChart O u₁ (Function.update 1 j s)) 1 := by
    have h1 : ContinuousAt (torChart O u₁) (Function.update (1 : Fin k → Residue O) j 1) := by
      rw [hupd]
      exact continuousAt_torChart hnz fun _ => one_ne_zero
    exact h1.comp (continuous_const.update j continuous_id).continuousAt
  have hγ1 : normalizedChart O u₁ (Function.update 1 j (1 : Residue O)) = u₁ := by
    rw [hupd, normalizedChart_one]
  have hN : U₀ ∩ interior U ∩ Φ ⁻¹' V₀ ∈ 𝓝 u₁ :=
    inter_mem (inter_mem (hU₀.mem_nhds huU₀) (isOpen_interior.mem_nhds hu₁))
      (hcont.preimage_mem_nhds (hV₀.mem_nhds hvV₀))
  refine ⟨?_, hmem u₁ huU₀ (interior_subset hu₁) hvV₀⟩
  have := hγ.preimage_mem_nhds (hγ1.symm ▸ hN)
  filter_upwards [this] with s hs
  exact hmem _ hs.1.1 (interior_subset hs.1.2) hs.2


end LocalFunction

section Canonical

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P
local notation "𝔸" => allParams (J := L) (P := P)

attribute [local instance] Preorder.topology

@[instance_reducible]
local instance ljRVOrder : LinearOrder (RV0 O) := rvLinearOrder O hO.out

/-- Mixed-tuple saturation in arity zero realizes descending definable RV families. -/
theorem MuVFInputs.rvCountableSaturation {S : SortedSubstructure M₀} (Idim : MuVFInputs S) :
    RVCountableSaturation S := by
  classical
  intro k
  apply GeneralizedEuler.Section5.realizes_descending_rv_family S
  let toMixed (s : TCsort) : WithBase S.carrier (RVVariables (Fin k)) s →
      WithBase S.carrier (MixedVariables 0 (Fin k)) s :=
    match s with
    | .vf => Sum.map id PEmpty.elim
    | .rv => id
  let toRV (s : TCsort) : WithBase S.carrier (MixedVariables 0 (Fin k)) s →
      WithBase S.carrier (RVVariables (Fin k)) s :=
    match s with
    | .vf => Sum.map id Fin.elim0
    | .rv => id
  have hback (s) (v) : toRV s (toMixed s v) = v := by
    cases s
    · rcases v with v | v
      · rfl
      · exact v.elim
    · rfl
  unfold RealizesFinitelySatisfiableTypes
  intro Δ hΔ
  let rename := fun φ : SortedFormula L E _ => φ.relabel toMixed
  obtain ⟨w, hw, hreal⟩ := Idim.recovery.saturated 0 (Fin k) inferInstance (rename '' Δ) (by
    intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.subset_set_image_iff.mp hC
    obtain ⟨v, hv, h⟩ := hΔ B hB
    refine ⟨fun s => v s ∘ toRV s, fun s c => ?_, ?_⟩
    · cases s <;> exact hv _ c
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      simpa only [rename, SortedFormula.realize_relabel, Function.comp_def, hback] using h φ hφ)
  refine ⟨fun s => w s ∘ toMixed s, fun s c => ?_, fun φ hφ => ?_⟩
  · cases s <;> exact hw _ c
  · simpa only [rename, SortedFormula.realize_relabel] using hreal _ (mem_image_of_mem rename hφ)

section Definability

variable {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
include hF

/-- `v_l = c · v_j` for a parameter `c` of the base. -/
theorem mixedPred_eq_const_mul {S : SortedSubstructure M₀} {I R : Type} (c : K)
    (hc : c ∈ S.carrier .vf) (l j : I) :
    MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) (_ : R → RV0 O) => v l = c * v j) := by
  have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
    (Var := VRVars I R) .vf l (vfMulTerm F (.var (.inl ⟨c, hc⟩)) (.var (.inr j)))
  unfold MixedPred
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, realize_vfMulTerm O hO.out P hF]
  rfl

/-- `(y₁ - y₂ - d (u - p))² < (e (u - p))²`. -/
theorem mixedPred_increment_sq_lt {S : SortedSubstructure M₀} {I R : Type} (e u p y₁ y₂ d : I) :
    MixedPred (O := O) (J := L) (P := P) S (fun (v : I → K) (_ : R → RV0 O) =>
      (v y₁ - v y₂ - v d * (v u - v p)) * (v y₁ - v y₂ - v d * (v u - v p)) <
        (v e * (v u - v p)) * (v e * (v u - v p))) := by
  let x : SortedTerm L E (fun s => (S.carrier s : Type u) ⊕ VRVars I R s) .vf :=
    vfSubTerm F (.var (.inr u)) (.var (.inr p))
  let σ := vfSubTerm F (vfSubTerm F (.var (.inr y₁)) (.var (.inr y₂)))
    (vfMulTerm F (.var (.inr d)) x)
  let τ := vfMulTerm F (.var (.inr e)) x
  refine (MixedPred.lt hF (vfMulTerm F σ σ) (vfMulTerm F τ τ)).congr fun v t => ?_
  simp only [σ, τ, x, realize_vfSubTerm O hO.out P hF, realize_vfMulTerm O hO.out P hF]
  rfl

/-- **Having a given partial derivative is definable**: `d` is the partial derivative in the
coordinate `j` of the `i`th coordinate of a map `Fs` with a definable graph, at `a`. -/
theorem mixedPred_hasPartial {S : SortedSubstructure M₀} {k : ℕ} {R : Type}
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := R)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl))) (i j : Fin k) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Unit) (R := R)
      (fun v _ => HasOrderDerivativeAt (fun r => Fs (Function.update (v ∘ Sum.inl) j r) i)
        (v (Sum.inl j)) (v (Sum.inr ()))) := by
  -- coordinates: `a`, `d`, `ε`, `δ`, the new coordinate `w`, the values `y₁`, `y₂`
  let I₂ := (Fin k ⊕ Unit) ⊕ Unit
  let I₃ := I₂ ⊕ Unit
  let I₄ := I₃ ⊕ (Unit ⊕ (Fin k ⊕ Fin k))
  let a (c : Fin k) : I₄ := .inl (.inl (.inl (.inl c)))
  let d : I₄ := .inl (.inl (.inl (.inr ())))
  let ε : I₄ := .inl (.inl (.inr ()))
  let δ : I₄ := .inl (.inr ())
  let w : I₄ := .inr (.inl ())
  let y₁ (c : Fin k) : I₄ := .inr (.inr (.inl c))
  let y₂ (c : Fin k) : I₄ := .inr (.inr (.inr c))
  have val₁ : MixedPred (O := O) (J := L) (P := P) S (fun (v : I₄ → K) (t : R → RV0 O) =>
      (fun c => v (y₁ c)) = Fs (Function.update (fun c => v (a c)) j (v w))) :=
    (hFs.comap (Sum.elim (fun c => if c = j then w else a c) y₁) id).congr fun v t => by
      change (fun c => v (y₁ c)) = Fs (fun c => v (if c = j then w else a c)) ↔ _
      have he := Function.comp_update v a j w
      simp only [Function.comp_def, Function.update_apply] at he
      rw [he]
  have val₂ : MixedPred (O := O) (J := L) (P := P) S (fun (v : I₄ → K) (t : R → RV0 O) =>
      (fun c => v (y₂ c)) = Fs (fun c => v (a c))) :=
    hFs.comap (Sum.elim a y₂) id
  have h₄ := ((MixedPred.abs_sub_lt hF w (a j) δ).and (MixedPred.eq_vf (R := R) w (a j)).not).imp
    (val₁.imp (val₂.imp (mixedPred_increment_sq_lt hF ε w (a j) (y₁ i) (y₂ i) d)))
  have h₃ := (MixedPred.pos hF (.inr () : I₃)).and (h₄.forall_vf (Y := Unit ⊕ (Fin k ⊕ Fin k)))
  have h₂ := (MixedPred.pos hF (.inr () : I₂)).imp (h₃.exists_vf (Y := Unit))
  refine (h₂.forall_vf (Y := Unit)).congr fun v t => ?_
  have key : ∀ (x dd ε h : K) (y₁' y₂' : K), 0 < ε → h ≠ 0 →
      ((y₁' - y₂' - dd * h) * (y₁' - y₂' - dd * h) < (ε * h) * (ε * h) ↔
        |(y₁' - y₂') / h - dd| < ε) := by
    intro x dd ε h y₁' y₂' hε hh
    have e1 : (y₁' - y₂') / h - dd = (y₁' - y₂' - dd * h) / h := by field_simp
    rw [e1, abs_div, div_lt_iff₀ (abs_pos.mpr hh), ← abs_of_pos hε, ← abs_mul,
      abs_lt_iff_mul_self_lt, abs_of_pos hε]
  constructor
  · intro H ε hε
    obtain ⟨dd, hdd, hall⟩ := H (fun _ => ε) hε
    simp only [a, d, δ, w, y₁, y₂, Sum.elim_inl, Sum.elim_inr] at hall hdd
    refine ⟨dd (), hdd, fun h hh hlt => ?_⟩
    have := hall (Sum.elim (fun _ => v (Sum.inl j) + h)
      (Sum.elim (Fs (Function.update (v ∘ Sum.inl) j (v (Sum.inl j) + h))) (Fs (v ∘ Sum.inl))))
      ⟨⟨by simp; linarith [(abs_lt.mp hlt).2], by simp; linarith [(abs_lt.mp hlt).1]⟩,
        by simpa using hh⟩
      rfl rfl
    simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left] at this
    have hx : Function.update (v ∘ Sum.inl) j (v (Sum.inl j)) = v ∘ Sum.inl :=
      Function.update_eq_self j _
    simp only [hx]
    exact (key 0 _ ε h _ _ hε hh).mp this
  · intro H e he
    obtain ⟨δ', hδ, hall⟩ := H (e ()) he
    refine ⟨fun _ => δ', hδ, fun z hz h1 h2 => ?_⟩
    simp only [a, d, ε, δ, w, y₁, y₂, Sum.elim_inl, Sum.elim_inr] at hz h1 h2 ⊢
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    have hh : z (Sum.inl ()) - v (Sum.inl j) ≠ 0 := sub_ne_zero.mpr hz3
    have hlt : |z (Sum.inl ()) - v (Sum.inl j)| < δ' := abs_lt.mpr ⟨by linarith, hz1⟩
    have := hall _ hh hlt
    simp only [add_sub_cancel, Function.comp_def] at this
    have hx : Function.update (fun x => v (Sum.inl x)) j (v (Sum.inl j)) = fun x => v (Sum.inl x) :=
      Function.update_eq_self j _
    rw [hx] at this
    rw [congrFun h1 i, congrFun h2 i]
    exact (key 0 _ _ _ _ _ he hh).mpr this


/-- The field Jacobian at a point of a definable map is definable. -/
theorem mixedPred_hasVFJacobian_field {S : SortedSubstructure M₀} {d : ℕ} {R : Type}
    {g : (Fin d → K) → Fin d → K}
    (hg : MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Fin d) (R := R)
      (fun v _ => v ∘ Sum.inr = g (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin d ⊕ Unit) (R := R)
      (fun v _ => HasVFJacobianAt g (v ∘ Sum.inl) (v (.inr ()))) := by
  let I := (Fin d ⊕ Unit) ⊕ (Fin d × Fin d)
  let W := fun s => (S.carrier s : Type u) ⊕ VRVars I R s
  have hD : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := R)
      (fun v _ => ∀ i j : Fin d, HasOrderDerivativeAt
        (fun r => g (Function.update (fun c => v (.inl (.inl c))) j r) i)
        (v (.inl (.inl j))) (v (.inr (i, j)))) :=
    (MixedPred.iInter fun (ij : Fin d × Fin d) =>
      (Section4.mixedPred_hasPartial hF g hg ij.1 ij.2).comap
        (Sum.elim (fun c => (.inl (.inl c) : I)) (fun _ => .inr ij)) id).congr
      fun _ _ => Prod.forall
  obtain ⟨τ, hτ⟩ := exists_det_term O hO.out P (W := W) (F := F)
    (fun i j => (.var (.inr (.inr (i, j))) : SortedTerm L E W .vf)) hF
  have hdet : MixedPred (O := O) (J := L) (P := P) S (I := I) (R := R)
      (fun v _ => v (.inl (.inr ())) = Matrix.det (fun i j => v (.inr (i, j)))) := by
    have h := SortedDefinableOver.coordinate_eq_term (M := M₀) (A := S.carrier)
      (Var := VRVars I R) .vf (.inl (.inr ())) τ
    unfold MixedPred
    convert h using 1
    ext x
    simp only [mem_ofPred_eq]
    rw [hτ]
    rfl
  refine ((hD.and hdet).exists_vf (Y := Fin d × Fin d)).congr fun _ _ => ?_
  exact ⟨fun ⟨D, hD, hdet⟩ => ⟨Matrix.of fun i j => D (i, j), hD, hdet.symm⟩,
    fun ⟨D, hD, hdet⟩ => ⟨fun ij => D ij.1 ij.2, hD, hdet.symm⟩⟩

/-- **The Jacobian identity is definable**: `Fs` has a `VF`-Jacobian at `a` whose leading term is
the `RV`-coordinate `t ()`. -/
theorem mixedPred_hasVFJacobian_rv {S : SortedSubstructure M₀} {k : ℕ}
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Unit)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl))) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Unit)
      (fun a t => ∃ J : K, HasVFJacobianAt Fs a J ∧ rv O J = t ()) := by
  have hj := Section4.mixedPred_hasVFJacobian_field hF hFs
  refine ((hj.and (mixedPred_rv_eq (Sum.inr ()) ())).exists_vf (Y := Unit)).congr
    fun _ _ => ⟨fun ⟨j, hJ, hr⟩ => ⟨j (), hJ, hr.symm⟩,
      fun ⟨J, hJ, hr⟩ => ⟨fun _ => J, hJ, hr.symm⟩⟩

omit hF in
/-- The points whose product with the parameters `u₀` lies in a definable set form a definable
set. -/
theorem isRVSet_scaled_mem {S : SortedSubstructure M₀} {I : Type} [Finite I] (u₀ : I → RV0 O)
    (hu₀ : ∀ i, u₀ i ∈ S.carrier .rv) {N : Set (I → RV0 O)} (hN : isRVSet M₀ S N) :
    isRVSet M₀ S {r : I → RV0 O | (fun i => u₀ i * r i) ∈ N} := by
  -- coordinates: `r`, then the parameters `q = u₀` and the products `p = q r`
  have hq : MixedPred (O := O) (J := L) (P := P) S (I := Empty ⊕ Empty)
      (fun _ (t : I ⊕ (I ⊕ I) → RV0 O) => ∀ i, t (.inr (.inl i)) = u₀ i) :=
    MixedPred.iInter fun i => mixedPred_rv_eq_param _ _ (hu₀ i)
  have hp : MixedPred (O := O) (J := L) (P := P) S (I := Empty ⊕ Empty)
      (fun _ (t : I ⊕ (I ⊕ I) → RV0 O) =>
        ∀ i, t (.inr (.inr i)) = t (.inr (.inl i)) * t (.inl i)) :=
    MixedPred.iInter fun i => (mixedPred_of_isRVSet (I := Empty ⊕ Empty)
      (isRVSet_mul (S := S) (I := Fin 3) 0 1 2)
      (![.inr (.inl i), .inl i, .inr (.inr i)] : Fin 3 → I ⊕ (I ⊕ I))).congr fun _ _ => Iff.rfl
  have hpN := mixedPred_of_isRVSet (I := Empty ⊕ Empty) hN (fun i => (.inr (.inr i) : I ⊕ (I ⊕ I)))
  have h := (((hq.and hp).and hpN).exists_mixed (Y := Empty) (Z := I ⊕ I))
  refine isRVSet_of_mixedPred (h.congr fun v r => ?_)
  constructor
  · rintro ⟨-, z, ⟨hz1, hz2⟩, hz3⟩
    have e : (fun i => u₀ i * r i) = fun i => Sum.elim r z (.inr (.inr i)) := funext fun i => by
      rw [hz2 i, hz1 i]
      rfl
    change (fun i => u₀ i * r i) ∈ N
    rw [e]
    exact hz3
  · intro hr
    exact ⟨Empty.elim, Sum.elim (fun i => u₀ i) (fun i => u₀ i * r i),
      ⟨fun i => rfl, fun i => rfl⟩, hr⟩

omit hF in
/-- The graph of one coordinate of a map with a definable graph is definable. -/
theorem isRVSet_coordinate_graph {S : SortedSubstructure M₀} {k : ℕ} {U : Set (Fin k → RV0 O)}
    (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)}) (i : Fin k) :
    isRVSet M₀ S
      {w : Fin k ⊕ Unit → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr ()) = Φ (w ∘ Sum.inl) i} := by
  have h1 := mixedPred_of_isRVSet (I := Empty ⊕ Empty) hΦ
    (Sum.elim (fun j => (.inl (.inl j) : (Fin k ⊕ Unit) ⊕ Fin k)) Sum.inr)
  have h2 : MixedPred (O := O) (J := L) (P := P) S (I := Empty ⊕ Empty)
      (fun _ (t : (Fin k ⊕ Unit) ⊕ Fin k → RV0 O) => t (.inl (.inr ())) = t (.inr i)) :=
    MixedPred.eq_rv _ _
  refine isRVSet_of_mixedPred (((h1.and h2).exists_mixed (Y := Empty) (Z := Fin k)).congr
    fun v r => ?_)
  constructor
  · rintro ⟨-, z, ⟨hU, hz⟩, he⟩
    refine ⟨hU, he.trans ?_⟩
    exact congrFun hz i
  · rintro ⟨hU, he⟩
    exact ⟨Empty.elim, Φ (r ∘ Sum.inl), ⟨hU, rfl⟩, he⟩

omit hF [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The residue labels of the chart at `u₀` with values in `N`, embedded in `RV`. -/
theorem embeddedResidueSet_chart {k : ℕ} (u₀ : Fin k → RV0 O) (N : Set (Fin k → RV0 O)) :
    embeddedResidueSet O {x : Fin k → Residue O | (∀ i, x i ≠ 0) ∧ torChart O u₀ x ∈ N} =
      {r | (∀ i, unsignedValue O (r i) = 1) ∧ (fun i => u₀ i * r i) ∈ N} := by
  rw [embeddedResidueSet_eq_image]
  ext r
  constructor
  · rintro ⟨x, ⟨hx0, hxN⟩, rfl⟩
    exact ⟨fun i => unsignedValue_residueRV_of_ne_zero O (hx0 i), hxN⟩
  · rintro ⟨h1, hN⟩
    have hr : ∀ i, r i ∈ range (residueRV O) := fun i => by
      rw [range_residueRV]
      exact Or.inr (h1 i)
    have e : residueRV O ∘ (rvResidue O ∘ r) = r :=
      funext fun i => residueRV_rvResidue_of_mem_range O (hr i)
    refine ⟨rvResidue O ∘ r, ⟨fun i h0 => ?_, ?_⟩, e⟩
    · have := residueRV_rvResidue_of_mem_range O (hr i)
      rw [show rvResidue O (r i) = 0 from h0, residueRV_zero] at this
      have h1i := h1 i
      rw [← this, map_zero] at h1i
      exact zero_ne_one h1i
    · change (fun i => u₀ i * residueRV O ((rvResidue O ∘ r) i)) ∈ N
      simpa only [← Function.comp_apply (f := residueRV O), e] using hN

omit hF in
/-- **The residue contraction in a chart is definable**: on the labels `x ∈ W`, the function
`x ↦ res(Φ(u₀ x)_i / c)`, extended by `0`, has a definable graph, embedded in `RV`. -/
theorem isRVSet_chartContraction {S : SortedSubstructure M₀} {k : ℕ} {U : Set (Fin k → RV0 O)}
    (u₀ : Fin k → RV0 O) (hu₀ : ∀ j, u₀ j ∈ S.carrier .rv) (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    {W : Set (Fin k → Residue O)} (hWdef : isRVSet M₀ S (embeddedResidueSet O W))
    (hWU : ∀ x ∈ W, torChart O u₀ x ∈ U) (i : Fin k) {c : RV0 O} (hc : c ∈ S.carrier .rv)
    (hc0 : c ≠ 0) (hval : ∀ x ∈ W, unsignedValue O (Φ (torChart O u₀ x) i) = unsignedValue O c)
    (g : (Fin k → Residue O) → Residue O)
    (hgW : ∀ x ∈ W, g x = rvResidue O (Φ (torChart O u₀ x) i / c)) (hgn : ∀ x ∉ W, g x = 0) :
    isRVSet M₀ S (embeddedResidueSet O
      {w : Fin k ⊕ Unit → Residue O | w (.inr ()) = g (w ∘ Sum.inl)}) := by
  classical
  set E := embeddedResidueSet O W with hE
  have hEimg : E = (fun x : Fin k → Residue O => residueRV O ∘ x) '' W :=
    embeddedResidueSet_eq_image O W
  have hinj : Function.Injective fun x : Fin k → Residue O => residueRV O ∘ x :=
    fun x y h => funext fun j => residueRV_injective O (congrFun h j)
  -- the two parts: labels in `W`, and labels outside `W` with the value `0`
  set A₁ : Set (Fin k ⊕ Unit → RV0 O) := {r | r ∘ Sum.inl ∈ E} ∩
    {r | (fun j => Sum.elim u₀ (fun _ => c) j * r j) ∈
      {w : Fin k ⊕ Unit → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr ()) = Φ (w ∘ Sum.inl) i}}
  set A₂ : Set (Fin k ⊕ Unit → RV0 O) :=
    {r | ∀ j, r (.inl j) = 0 ∨ unsignedValue O (r (.inl j)) = 1} ∩ {r | r ∘ Sum.inl ∈ E}ᶜ ∩
      {r | r (.inr ()) = 0}
  have hset : embeddedResidueSet O
      {w : Fin k ⊕ Unit → Residue O | w (.inr ()) = g (w ∘ Sum.inl)} = A₁ ∪ A₂ := by
    rw [embeddedResidueSet_eq_image]
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hx : w ∘ Sum.inl ∈ W
      · left
        refine ⟨hEimg ▸ ⟨_, hx, rfl⟩, hWU _ hx, ?_⟩
        change c * residueRV O (w (.inr ())) = Φ (torChart O u₀ (w ∘ Sum.inl)) i
        rw [hw, hgW _ hx, residueRV_rvResidue_of_mem_range O
          (div_mem_range_residueRV hc0 (hval _ hx))]
        exact mul_div_cancel₀ (G₀ := RV0 O) _ hc0
      · right
        refine ⟨⟨fun j => ?_, fun hE' => hx ?_⟩, ?_⟩
        · have h := (range_residueRV (O := O)).le (mem_range_self (w (.inl j)))
          exact h
        · rw [hEimg] at hE'
          obtain ⟨x', hx', he⟩ := hE'
          have h' : x' = w ∘ Sum.inl := hinj he
          rw [h'] at hx'
          exact hx'
        · change residueRV O (w (.inr ())) = 0
          rw [hw, hgn _ hx, residueRV_zero]
    · rintro (⟨hE', hU', heq⟩ | ⟨⟨hr, hnE⟩, h0⟩)
      · rw [hEimg] at hE'
        obtain ⟨x, hx, hxr⟩ := hE'
        have hchart : torChart O u₀ x = fun j => u₀ j * r (.inl j) := funext fun j => by
          change u₀ j * residueRV O (x j) = _
          rw [show residueRV O (x j) = r (.inl j) from congrFun hxr j]
        have heq' : c * r (.inr ()) = Φ (torChart O u₀ x) i := by rw [hchart]; exact heq
        have hrinr : r (.inr ()) = Φ (torChart O u₀ x) i / c := by
          rw [← heq']
          exact (rv_mul_div_cancel_left O hc0 (r (.inr ()))).symm
        have hrange : r (.inr ()) ∈ range (residueRV O) :=
          hrinr ▸ div_mem_range_residueRV hc0 (hval x hx)
        refine ⟨Sum.elim x fun _ => rvResidue O (r (.inr ())), ?_, ?_⟩
        · change rvResidue O (r (.inr ())) = g x
          rw [hgW x hx, hrinr]
        · funext j
          rcases j with j | j
          · exact congrFun hxr j
          · exact residueRV_rvResidue_of_mem_range O hrange
      · have hrange : ∀ j, r (.inl j) ∈ range (residueRV O) := fun j => by
          rw [range_residueRV]
          exact hr j
        set x : Fin k → Residue O := fun j => rvResidue O (r (.inl j))
        have hxr : residueRV O ∘ x = r ∘ Sum.inl :=
          funext fun j => residueRV_rvResidue_of_mem_range O (hrange j)
        have hx : x ∉ W := fun hx => hnE (hEimg ▸ ⟨x, hx, hxr⟩)
        refine ⟨Sum.elim x fun _ => 0, ?_, ?_⟩
        · change (0 : Residue O) = g x
          rw [hgn x hx]
        · funext j
          rcases j with j | j
          · exact congrFun hxr j
          · exact (residueRV_zero O).trans h0.symm
  rw [hset]
  have hEl : isRVSet M₀ S {r : Fin k ⊕ Unit → RV0 O | r ∘ Sum.inl ∈ E} := isRVSet_precomp _ hWdef
  refine SortedDefinableOver.union (isRVSet_inter hEl (isRVSet_scaled_mem _ (fun j => ?_)
    (isRVSet_coordinate_graph Φ hΦ i))) (isRVSet_inter (isRVSet_inter ?_ (isRVSet_compl hEl))
      (isRVSet_eq_param _ _ (zero_mem_base (S := S))))
  · rcases j with j | j
    · exact hu₀ j
    · exact hc
  · rw [← Set.iInter_ofPred]
    exact isRVSet_iInter fun j => SortedDefinableOver.union
      (isRVSet_eq_param (S := S) _ _ (zero_mem_base (S := S))) (isRVSet_unit (S := S) _)

/-- A Jacobian with leading term satisfying a definable relation with the tags is definable. -/
theorem mixedPred_exists_jacobian_rv {S : SortedSubstructure M₀} {k m : ℕ}
    {Fs : (Fin k → K) → Fin k → K}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    {Q : (Fin m → RV0 O) → RV0 O → Prop}
    (hQ : isRVSet M₀ S {w : Fin m ⊕ Fin 1 → RV0 O | Q (w ∘ Sum.inl) (w (.inr 0))}) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k) (R := Fin m)
      (fun a u => ∃ J : K, HasVFJacobianAt Fs a J ∧ Q u (rv O J)) := by
  have hJ := (Section4.mixedPred_hasVFJacobian_rv hF Fs
    (hFs.comap id (Empty.elim : Empty → Unit))).comap (I' := Fin k ⊕ Empty)
      (R' := Fin m ⊕ Unit) Sum.inl (fun _ => Sum.inr ())
  have hQu := mixedPred_of_isRVSet (I := Fin k ⊕ Empty) hQ
    (Sum.elim Sum.inl (fun _ => Sum.inr ()))
  refine ((hQu.and hJ).exists_mixed (Y := Empty) (Z := Unit)).congr fun _ _ => ?_
  exact ⟨fun ⟨_, _, hQz, J, hJa, hJz⟩ => ⟨J, hJa, hJz.symm ▸ hQz⟩,
    fun ⟨J, hJa, hQJ⟩ => ⟨Empty.elim, fun _ => rv O J, hQJ, J, hJa, rfl⟩⟩

omit hF in
/-- Projecting over the field points of each RV-polydisc preserves definability. -/
theorem isRVSet_exists_over_rv {S : SortedSubstructure M₀} {k : ℕ}
    {Q : (Fin k → K) → (Fin k → RV0 O) → Prop}
    (hQ : MixedPred (O := O) (J := L) (P := P) S Q) :
    isRVSet M₀ S {u | ∃ a, rv O ∘ a = u ∧ Q a u} := by
  have hrv : MixedPred (O := O) (J := L) (P := P) S
      (fun (a : Fin k → K) (u : Fin k → RV0 O) => ∀ l, u l = rv O (a l)) :=
    MixedPred.iInter fun l => mixedPred_rv_eq l l
  have h := ((hrv.and hQ).comap (I' := Empty ⊕ Fin k) (R' := Fin k ⊕ Empty)
    Sum.inr Sum.inl).exists_mixed (Y := Fin k) (Z := Empty)
  exact Section4.isRVSet_of_mixedPred (h.congr fun _ _ =>
    ⟨fun ⟨a, _, ha, h⟩ => ⟨a, funext fun l => (ha l).symm, h⟩,
      fun ⟨a, ha, h⟩ => ⟨a, Empty.elim, fun l => (congrFun ha l).symm, h⟩⟩)

omit hF in
/-- The set of `u ∈ U` over which, at some point of `u♯`, `Fs` has no `VF`-Jacobian whose leading
term `r` satisfies `R u r`. -/
def jacobianBadSet {k : ℕ} (U : Set (Fin k → RV0 O)) (R : (Fin k → RV0 O) → RV0 O → Prop)
    (Fs : (Fin k → K) → Fin k → K) : Set (Fin k → RV0 O) :=
  {u | u ∈ U ∧ ∃ a : Fin k → K, rv O ∘ a = u ∧ ¬ ∃ J : K, HasVFJacobianAt Fs a J ∧ R u (rv O J)}

/-- **The bad set of Lemma 4.20 is definable.** -/
theorem isRVSet_jacobianBadSet {S : SortedSubstructure M₀} {k : ℕ} {U : Set (Fin k → RV0 O)}
    (hU : isRVSet M₀ S U) (R : (Fin k → RV0 O) → RV0 O → Prop)
    (hR : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ R (w ∘ Sum.inl) (w (.inr 0))})
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl))) :
    isRVSet M₀ S (jacobianBadSet U R Fs) := by
  have hgood := Section4.mixedPred_exists_jacobian_rv hF hFs
    (Q := fun u r => u ∈ U ∧ R u r) hR
  have hUu := mixedPred_of_isRVSet (I := Fin k) (R := Fin k) hU id
  have h := Section4.isRVSet_exists_over_rv (hUu.and hgood.not)
  convert h using 1
  ext u
  exact ⟨fun ⟨hu, a, ha, hbad⟩ => ⟨a, ha, hu, fun ⟨J, hJ, _, hr⟩ => hbad ⟨J, hJ, hr⟩⟩,
    fun ⟨a, ha, hu, hbad⟩ => ⟨hu, a, ha, fun ⟨J, hJ, hr⟩ => hbad ⟨J, hJ, hu, hr⟩⟩⟩

end Definability

/-- **The chart of Lemma 4.20.** Let `Fs` be a map of `VF^k` with a definable graph that
`rv`-contracts to `Φ` on `U^♯`. Inside a definable `Z ⊆ U` with nonempty interior there is a point
`u₁ = u₀ x₁` (`x₁` in the residue chart `W` of a box around `u₀`), away from a given set `B₀` of
`RV`-dimension less than `k`, at which `Φ` is continuous, such that at every `a ∈ u₁^♯` the partial
derivatives of `Fs` are `d_i / c_j · X_ij` with `X_ij ∈ O`, `rv(c) = u₀`, `rv(d) = Φ(u₀)`, and
`res X_ij` the partial derivatives at `x₁` of the residue map `g(x) = res(Φ(u₀ x)/Φ(u₀))` (the first
paper's Corollary 3.32 in the chart `y ↦ c y`, `z ↦ z / Fs(c)`). -/
theorem exists_chartPoint {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (tsmooth : TorsorGenericSmoothness O M₀)
    (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : ℕ} {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0)
    (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0)
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a))
    {Z : Set (Fin k → RV0 O)} (hZdef : isRVSet M₀ S Z) (hZU : Z ⊆ U) (hZne : (interior Z).Nonempty)
    {B₀ : Set (Fin k → RV0 O)} (hB₀ : isRVSet M₀ S B₀) (hB₀k : RVDimLT O B₀ k) :
    ∃ (u₀ : Fin k → RV0 O) (c d : Fin k → K) (W : Set (Fin k → Residue O))
      (g : Fin k → (Fin k → Residue O) → Residue O) (x₁ : Fin k → Residue O),
      u₀ ∈ U ∧ (∀ i, rv O (c i) = u₀ i) ∧ (∀ i, rv O (d i) = Φ u₀ i) ∧ IsOpen W ∧
      (∀ t ∈ W, ∀ j, t j ≠ 0) ∧ (∀ x ∈ W, torChart O u₀ x ∈ U) ∧
      (∀ x ∈ W, ∀ i, unsignedValue O (Φ (torChart O u₀ x) i) = unsignedValue O (Φ u₀ i)) ∧
      (∀ i, ∀ x ∈ W, g i x = rvResidue O (Φ (torChart O u₀ x) i / Φ u₀ i)) ∧ x₁ ∈ W ∧
      torChart O u₀ x₁ ∈ Z ∧ torChart O u₀ x₁ ∉ B₀ ∧ torChart O u₀ x₁ ∈ interior U ∧
      ContinuousAt Φ (torChart O u₀ x₁) ∧
      ∀ a : Fin k → K, rv O ∘ a = torChart O u₀ x₁ → ∃ X : Fin k → Fin k → O, ∀ i j,
        HasOrderDerivativeAt (fun r => Fs (Function.update a j r) i) (a j) (d i / c j * X i j) ∧
        IsLocalRing.residue O (X i j) = orderPartial j (g i) x₁ := by
  classical
  -- the discontinuity locus of `Φ` (Section 3, generic continuity)
  obtain ⟨Y, hY, hYk, hYc⟩ := exists_small_discontinuity tsmooth laws T separate Φ hU hΦ hUnz hΦnz
  -- a point `u₀` of the interior of the bad set away from `B₀ ∪ Y`
  have hZ : interior (B₀ ∪ Y) = ∅ :=
    dimensionWithBot_lt_arity_iff.mp (rvDimLT_union laws hB₀ hY hB₀k hYk)
  obtain ⟨u₀, hu₀⟩ := interior_diff_nonempty laws (Z := B₀ ∪ Y) (isRVSet_interior hZdef)
    (SortedDefinableOver.union hB₀ hY) isOpen_interior hZne hZ
  set Ω := interior (interior Z \ (B₀ ∪ Y)) with hΩ
  have hΩG : Ω ⊆ Z := fun u hu => interior_subset (interior_subset hu).1
  have hΩU : Ω ⊆ interior U := interior_maximal (fun u hu => hZU (hΩG hu)) isOpen_interior
  have hΩB : ∀ u ∈ Ω, u ∉ B₀ ∧ u ∉ Y := fun u hu =>
    ⟨fun h => (interior_subset hu).2 (Or.inl h), fun h => (interior_subset hu).2 (Or.inr h)⟩
  have hu₀U : u₀ ∈ U := interior_subset (hΩU hu₀)
  -- a box `N` around `u₀` inside `Ω` on which `Φ` keeps the values of `Φ(u₀)`
  have hnhds : Ω ∩ Φ ⁻¹' {v | ∀ i, unsignedValue O (v i) = unsignedValue O (Φ u₀ i)} ∈ 𝓝 u₀ :=
    by
    have hA :
        IsOpen {v : Fin k → RV0 O | ∀ i, unsignedValue O (v i) = unsignedValue O (Φ u₀ i)} := by
      have h : {v : Fin k → RV0 O | ∀ i, unsignedValue O (v i) = unsignedValue O (Φ u₀ i)} =
          ⋂ i, (fun v : Fin k → RV0 O => v i) ⁻¹'
            (unsignedValue O ⁻¹' {unsignedValue O (Φ u₀ i)}) := by
        ext v
        simp
      rw [h]
      exact isOpen_iInter_of_finite fun i => (unsignedValue_fiber_isOpen O hO.out
        ((map_ne_zero (G₀ := RV0 O) (M₀' := O.ValueGroup) (unsignedValue O)).mpr
          (hΦnz u₀ hu₀U i))).preimage (continuous_apply i)
    exact inter_mem (isOpen_interior.mem_nhds hu₀)
      ((hYc u₀ (hΩU hu₀) (hΩB u₀ hu₀).2).preimage_mem_nhds (hA.mem_nhds fun i => rfl))
  obtain ⟨lo, hi, hbox, hboxsub⟩ :=
    (mem_interior_iff_box _ u₀).mp (mem_interior_iff_mem_nhds.mpr hnhds)
  set N : Set (Fin k → RV0 O) := {u | ∀ i, lo i < u i ∧ u i < hi i} with hN
  -- the residue chart
  set W : Set (Fin k → Residue O) := {x | (∀ i, x i ≠ 0) ∧ torChart O u₀ x ∈ N} with hW
  have hu₀nz : ∀ i, u₀ i ≠ 0 := hUnz u₀ hu₀U
  have hWo : IsOpen W := by
    have hnz : IsOpen {x : Fin k → Residue O | ∀ i, x i ≠ 0} := by
      have h : {x : Fin k → Residue O | ∀ i, x i ≠ 0} =
          ⋂ i, (fun x : Fin k → Residue O => x i) ⁻¹' {0}ᶜ := by
        ext x
        simp
      rw [h]
      exact isOpen_iInter_of_finite fun i => isOpen_compl_singleton.preimage (continuous_apply i)
    have hc : ContinuousOn (torChart O u₀) {x : Fin k → Residue O | ∀ i, x i ≠ 0} :=
      fun x hx => (continuousAt_torChart hu₀nz hx).continuousWithinAt
    exact hc.isOpen_inter_preimage hnz (isOpen_box lo hi)
  have hWnz : ∀ t ∈ W, ∀ j, t j ≠ 0 := fun t ht => ht.1
  have hW1 : (1 : Fin k → Residue O) ∈ W :=
    ⟨fun _ => one_ne_zero, by
      change normalizedChart O u₀ 1 ∈ N
      rw [normalizedChart_one]
      exact hbox⟩
  have hWdef : isRVSet M₀ 𝔸 (embeddedResidueSet O W) := by
    have h1 : isRVSet M₀ 𝔸 {r : Fin k → RV0 O | ∀ i, unsignedValue O (r i) = 1} := by
      rw [← Set.iInter_ofPred]
      exact isRVSet_iInter fun i => isRVSet_unit (S := 𝔸) i
    rw [hW, embeddedResidueSet_chart]
    exact isRVSet_inter h1 (isRVSet_scaled_mem u₀ (fun _ => mem_univ _) (isRVSet_box lo hi))
  -- the parameters `c ∈ u₀♯` and `d = Fs(c)`
  choose c hc using fun i => rv_surjective O (u₀ i)
  set d : Fin k → K := Fs c with hd
  -- the normalized lift `f` and its contraction `g`
  set f : Fin k → (Fin k → K) → K := fun i y => Fs (fun l => c l * y l) i / d i with hf
  set g : Fin k → (Fin k → Residue O) → Residue O := fun i x =>
    if x ∈ W then rvResidue O (Φ (torChart O u₀ x) i / Φ u₀ i) else 0 with hg
  have hc' : rv O ∘ c = u₀ := funext hc
  have hWU : ∀ x ∈ W, torChart O u₀ x ∈ U := fun x hx => hZU (hΩG (hboxsub _ hx.2).1)
  have hval : ∀ x ∈ W, ∀ i, unsignedValue O (Φ (torChart O u₀ x) i) = unsignedValue O (Φ u₀ i) :=
    fun x hx => (hboxsub _ hx.2).2
  have hgW : ∀ i, ∀ x ∈ W, g i x = rvResidue O (Φ (torChart O u₀ x) i / Φ u₀ i) :=
    fun i x hx => ite_eq_left hx
  have hred : ∀ i, ReducesOn O W (f i) (g i) := fun i =>
    reducesOn_normalized Φ Fs hlift hu₀U (hΦnz u₀ hu₀U) hc' hWnz hWU hval g hgW i
  have hd0 : ∀ i, d i ≠ 0 := fun i h0 => by
    have h2 := congrFun (hlift c (hc' ▸ hu₀U)) i
    rw [hc'] at h2
    exact hΦnz u₀ hu₀U i (by rw [← h2]; change rv O (d i) = 0; rw [h0, map_zero])
  have hFs𝔸 : MixedPred (O := O) (J := L) (P := P) 𝔸 (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)) :=
    SortedDefinableOver.mono hFs fun _ => subset_univ _
  have hfdef : ∀ i, MixedPred 𝔸 (I := Fin k ⊕ Unit) (R := Empty)
      (fun v _ => v (.inr ()) = f i (v ∘ Sum.inl)) := fun i => by
    -- coordinates: `y`, the value; then `z = c y` and `w = Fs z`
    have h1 : MixedPred (O := O) (J := L) (P := P) 𝔸
        (I := (Fin k ⊕ Unit) ⊕ (Fin k ⊕ Fin k)) (R := Empty)
        (fun v _ => ∀ l, v (.inr (.inl l)) = c l * v (.inl (.inl l))) :=
      MixedPred.iInter fun l => mixedPred_eq_const_mul hF (c l) (mem_univ _) _ _
    have h2 : MixedPred (O := O) (J := L) (P := P) 𝔸
        (I := (Fin k ⊕ Unit) ⊕ (Fin k ⊕ Fin k)) (R := Empty)
        (fun v _ => (fun l => v (.inr (.inr l))) = Fs (fun l => v (.inr (.inl l)))) :=
      (hFs𝔸.comap (Sum.elim (fun l => .inr (.inl l)) (fun l => .inr (.inr l))) id).congr
        fun _ _ => Iff.rfl
    have h3 : MixedPred (O := O) (J := L) (P := P) 𝔸
        (I := (Fin k ⊕ Unit) ⊕ (Fin k ⊕ Fin k)) (R := Empty)
        (fun v _ => v (.inr (.inr i)) = d i * v (.inl (.inr ()))) :=
      mixedPred_eq_const_mul hF (d i) (mem_univ _) _ _
    refine ((h1.and (h2.and h3)).exists_vf (Y := Fin k ⊕ Fin k)).congr fun v t => ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨y, hz, hw, hout⟩
      have e : (fun l => y (.inl l)) = fun l => c l * v (.inl l) := funext hz
      change v (.inr ()) = Fs (fun l => c l * v (.inl l)) i / d i
      rw [← e, ← hw]
      change v (.inr ()) = y (.inr i) / d i
      rw [hout, mul_div_cancel_left₀ _ (hd0 i)]
    · intro h
      change v (.inr ()) = Fs (fun l => c l * v (.inl l)) i / d i at h
      refine ⟨Sum.elim (fun l => c l * v (.inl l)) (Fs fun l => c l * v (.inl l)),
        fun l => rfl, rfl, ?_⟩
      change Fs (fun l => c l * v (.inl l)) i = d i * v (.inr ())
      rw [h, mul_div_cancel₀ _ (hd0 i)]
  have hgdef : ∀ i, isRVSet M₀ 𝔸 (embeddedResidueSet O
      {w : Fin k ⊕ Unit → Residue O | w (.inr ()) = g i (w ∘ Sum.inl)}) := fun i =>
    isRVSet_chartContraction u₀ (fun _ => mem_univ _) Φ
      (SortedDefinableOver.mono hΦ fun _ => subset_univ _) hWdef hWU i (mem_univ _)
      (hΦnz u₀ hu₀U i) (fun x hx => hval x hx i) (g i) (hgW i) fun x hx => ite_eq_right hx
  -- Corollary 3.32 of the first paper
  obtain ⟨V, hVW, -, hVi, hV⟩ := rdi.partials 𝔸 W hWdef hWnz f g hfdef hgdef hred
  -- a point `x₁ ∈ W ∖ V`, over `u₁ = u₀ x₁ ∈ Z`
  obtain ⟨x₁, hx₁W, hx₁V⟩ : (W \ V).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have := interior_mono h (hWo.interior_eq.symm ▸ hW1)
    rw [hVi] at this
    exact this
  set u₁ := torChart O u₀ x₁ with hu₁
  have hu₁Ω : u₁ ∈ Ω := (hboxsub u₁ hx₁W.2).1
  have hc0 : ∀ j, c j ≠ 0 := fun j h0 =>
    hUnz u₀ hu₀U j (by rw [← hc j, h0, map_zero])
  have hd : ∀ i, rv O (d i) = Φ u₀ i := fun i => by
    have h2 := congrFun (hlift c (hc' ▸ hu₀U)) i
    rw [hc'] at h2
    exact h2
  refine ⟨u₀, c, d, W, g, x₁, hu₀U, hc, hd, hWo, hWnz, hWU, hval, hgW, hx₁W, hΩG hu₁Ω,
    (hΩB u₁ hu₁Ω).1, hΩU hu₁Ω, hYc u₁ (hΩU hu₁Ω) (hΩB u₁ hu₁Ω).2, fun a ha => ?_⟩
  -- `b = a / c` is a unit with residue `x₁`
  have hb : ∀ j, ∃ h : a j / c j ∈ O, IsLocalRing.residue O ⟨a j / c j, h⟩ = x₁ j := fun j =>
    div_mem_of_rv_eq (hc0 j) (by rw [hc j]; exact congrFun ha j)
  choose hbO hbres using hb
  set b : Fin k → O := fun j => ⟨a j / c j, hbO j⟩ with hbdef
  obtain ⟨X, hX⟩ := hV b (by
    have e : IsLocalRing.residue O ∘ b = x₁ := funext hbres
    rw [e]
    exact ⟨hx₁W, hx₁V⟩)
  -- the partial derivatives of `Fs` at `a = c · b`
  have hcb : (fun l => c l * ((b l : O) : K)) = a := funext fun l => mul_div_cancel₀ (a l) (hc0 l)
  have hFsD : ∀ i j, HasOrderDerivativeAt (fun r => Fs (Function.update a j r) i) (a j)
      (d i / c j * X i j) := fun i j => by
    have h := hasOrderDerivativeAt_partial_of_normalized Fs c d (fun l => ((b l : O) : K)) hc0 hd0
      i j (hX i j).1
    rw [hcb, show c j * ((b j : O) : K) = a j from congrFun hcb j] at h
    exact h
  have hbx : IsLocalRing.residue O ∘ b = x₁ := funext hbres
  exact ⟨fun i j => X i j, fun i j => ⟨hFsD i j, by rw [(hX i j).2, hbx]⟩⟩

/-- **The bad set of Lemma 4.20 has empty interior.** -/
theorem interior_jacobianBadSet_eq_empty {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (tsmooth : TorsorGenericSmoothness O M₀)
    (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : ℕ} {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0)
    (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0)
    (R : (Fin k → RV0 O) → RV0 O → Prop)
    (hR : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ R (w ∘ Sum.inl) (w (.inr 0))})
    (hR0 : ∀ u ∈ U, ¬ R u 0)
    {B₀ : Set (Fin k → RV0 O)} (hB₀ : isRVSet M₀ S B₀) (hB₀k : RVDimLT O B₀ k)
    (hRJ : ∀ u ∈ U, u ∉ B₀ → ∃ J : Residue O,
      HasNormalizedJacobian O (range fun x : U => (x.val, Φ x.val)) u (Φ u) J ∧
        R u (rvJacobian O u (Φ u) J))
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a)) :
    interior (jacobianBadSet U R Fs) = ∅ := by
  by_contra hne
  obtain ⟨u₀, c, d, W, g, x₁, hu₀U, hc, hd, hWo, hWnz, hWU, hval, hgW, hx₁W, hbadu, hu₁B₀,
    hu₁int, hcont₁, hpartials⟩ := exists_chartPoint laws tsmooth T separate rdi hF hU hUnz Φ hΦ
      hΦnz Fs hFs hlift (isRVSet_jacobianBadSet hF hU R hR Fs hFs) (fun u hu => hu.1)
      (nonempty_iff_ne_empty.mpr hne) hB₀ hB₀k
  set u₁ := torChart O u₀ x₁ with hu₁
  obtain ⟨hu₁U, a, ha, hbad⟩ := hbadu
  obtain ⟨X, hX⟩ := hpartials a ha
  obtain ⟨J₀, ⟨φ, D, hloc, hpart, hdet⟩, hRu₁⟩ := hRJ u₁ hu₁U hu₁B₀
  -- the partial derivatives of `g` at `x₁` from the normalized partials `D` of `Φ` at `u₁`
  have hu₁nz : ∀ i, u₁ i ≠ 0 := hUnz u₁ hu₁U
  have hgD : ∀ i j, orderPartial j (g i) x₁ = g i x₁ / x₁ j * D i j := fun i j => by
    obtain ⟨hl, hφ⟩ := localFunction_eq_eventually Φ φ hu₁int hu₁nz hcont₁ hloc j
    exact orderPartial_contraction u₀ Φ φ W hWo hWnz (fun x hx => hval x hx i)
      (fun x hx => hΦnz _ (hWU x hx) i) (hΦnz u₀ hu₀U i) (g i) (hgW i) hx₁W
      (hl.mono fun s hs => congrFun hs i) (congrFun hφ i) (hpart i j)
  -- the leading term of the Jacobian
  have hJ : HasVFJacobianAt Fs a (Matrix.of fun i j => d i / c j * (X i j : K)).det :=
    ⟨_, fun i j => (hX i j).1, rfl⟩
  have hXr : ∀ i j, IsLocalRing.residue O (X i j) = g i x₁ / x₁ j * D i j := fun i j => by
    rw [(hX i j).2, hgD i j]
  have hg0 : ∀ i, g i x₁ ≠ 0 := fun i => (hgW i x₁ hx₁W).symm ▸
    rvResidue_div_ne_zero (hΦnz u₀ hu₀U i) (hΦnz _ hu₁U i) (hval x₁ hx₁W i)
  have hD0 : D.det ≠ 0 := by
    intro h0
    apply hR0 u₁ hu₁U
    have e : rvJacobian O u₁ (Φ u₁) J₀ = 0 := by
      rw [← hdet, h0, rvJacobian, residueRV_zero]
      exact mul_zero ((∏ i, u₁ i)⁻¹ * ∏ i, Φ u₁ i)
    rw [← e]
    exact hRu₁
  have hΦu₁ : (fun i => Φ u₀ i * residueRV O (g i x₁)) = Φ u₁ := funext fun i => by
    rw [hgW i x₁ hx₁W, residueRV_rvResidue_of_mem_range O
      (div_mem_range_residueRV (hΦnz u₀ hu₀U i) (hval x₁ hx₁W i))]
    exact mul_div_cancel₀ (G₀ := RV0 O) (Φ u₁ i) (hΦnz u₀ hu₀U i)
  have hrv : rv O (Matrix.of fun i j => d i / c j * (X i j : K)).det =
      rvJacobian O u₁ (Φ u₁) J₀ := by
    have h := rv_det_eq_rvJacobian u₀ (Φ u₀) x₁ (fun i => g i x₁) c d hc hd
      (Matrix.of X) D hXr (fun j => hWnz x₁ hx₁W j) hg0 hD0
    rw [hΦu₁] at h
    rw [← hdet]
    exact h
  exact hbad ⟨_, hJ, by rw [hrv]; exact hRu₁⟩


/-- **Lemma 4.20** (identity labels, set level). Let `F♯` (`Fs`) be a map of `VF^k` with a
definable graph that `rv`-contracts to `Φ` on `U^♯`, and `R` a definable relation between points of
`U` and elements of `RV`, never satisfied by `0`, that holds for the `RV`-Jacobian of `Φ` outside a
definable set of `RV`-dimension less than `k`. Then, outside a definable set of `RV`-dimension less
than `k`, at every point `a` of `u^♯` the map `F♯` has a `VF`-Jacobian `J` with `R u (rv J)`. -/
theorem lemma_4_20 {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (tsmooth : TorsorGenericSmoothness O M₀)
    (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : ℕ} {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0)
    (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0)
    (R : (Fin k → RV0 O) → RV0 O → Prop)
    (hR : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ R (w ∘ Sum.inl) (w (.inr 0))})
    (hR0 : ∀ u ∈ U, ¬ R u 0)
    {B₀ : Set (Fin k → RV0 O)} (hB₀ : isRVSet M₀ S B₀) (hB₀k : RVDimLT O B₀ k)
    (hRJ : ∀ u ∈ U, u ∉ B₀ → ∃ J : Residue O,
      HasNormalizedJacobian O (range fun x : U => (x.val, Φ x.val)) u (Φ u) J ∧
        R u (rvJacobian O u (Φ u) J))
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a)) :
    isRVSet M₀ S (jacobianBadSet U R Fs) ∧ RVDimLT O (jacobianBadSet U R Fs) k ∧
      ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ a ∉ jacobianBadSet U R Fs →
        ∃ J : K, HasVFJacobianAt Fs a J ∧ R (rv O ∘ a) (rv O J) :=
  ⟨isRVSet_jacobianBadSet hF hU R hR Fs hFs,
    rvDimLT_of_interior_eq_empty (interior_jacobianBadSet_eq_empty laws tsmooth T separate rdi hF
      hU hUnz Φ hΦ hΦnz R hR hR0 hB₀ hB₀k hRJ Fs hFs hlift),
    fun a ha hb => by
      by_contra h
      exact hb ⟨ha, a, rfl, h⟩⟩

/-- An object of `μRV[k]` given by a definable set with the identity label and a definable
volume form (the `μRV` analogue of Section 3's `MuGammaRVObject.ofSet`). -/
@[expose]
def MuRVObject.ofSet {S : SortedSubstructure M₀} {k : ℕ} (U : Set (Fin k → RV0 O))
    (hU : isRVSet M₀ S U) (hnz : ∀ x ∈ U, ∀ i, x i ≠ 0) (ω : (Fin k → RV0 O) → RV0 O)
    (hωnz : ∀ x ∈ U, ω x ≠ 0)
    (hω : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)}) :
    MuRVObject M₀ S k where
  toRVObject := setRVObject U hU hnz
  form x := ω x.val
  form_ne_zero x := hωnz x.val x.property
  form_graph := by
    show SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) (I := Fin k) (D := U)
      fun x => fun _ : Fin 1 => (ω x.val : CanonicalSort O .rv))
    have e : rvGraph (X := CanonicalSort O) (I := Fin k) (D := U)
        (fun x => fun _ : Fin 1 => (ω x.val : CanonicalSort O .rv)) =
        {a : ∀ s, RVVariables (Fin k ⊕ Fin 1) s → CanonicalSort O s |
          a .rv ∈ {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧
            w (.inr 0) = ω (w ∘ Sum.inl)}} := by
      refine Set.ext fun a => ⟨?_, ?_⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨hx ▸ x.property, hx ▸ (congrFun h 0).symm⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨_, h⟩, rfl, funext fun j => (Fin.fin_one_eq_zero j ▸ h').symm⟩
    rw [e]
    exact hω

/-- A graph on a subtype is definable exactly when its tuple presentation is definable. -/
theorem definable_totalized_rvGraph {S : SortedSubstructure M₀} {d m : ℕ}
    {A : Set (Fin d → RV0 O)} (f : A → Fin m → RV0 O)
    (g : (Fin d → RV0 O) → Fin m → RV0 O) (hg : ∀ x : A, g x.val = f x) :
    SortedDefinableOver M₀ S.carrier (rvGraph (X := CanonicalSort O) f) ↔
      isRVSet M₀ S {w : Fin d ⊕ Fin m → RV0 O |
        w ∘ Sum.inl ∈ A ∧ w ∘ Sum.inr = g (w ∘ Sum.inl)} := by
  have he : rvGraph (X := CanonicalSort O) f =
      {a | a .rv ∘ Sum.inl ∈ A ∧ a .rv ∘ Sum.inr = g (a .rv ∘ Sum.inl)} := by
    ext a
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨hx ▸ x.property, (hy.symm.trans (hg x).symm).trans (congrArg g hx)⟩
    · rintro ⟨ha, h⟩
      exact ⟨⟨_, ha⟩, rfl, (hg ⟨_, ha⟩).symm.trans h.symm⟩
  rw [he]
  rfl

/-- The form relation of Lemma 4.20 is definable from graphs of RV representatives. -/
theorem isRVSet_liftFormRelation {S : SortedSubstructure M₀} {k : ℕ} {W : Type*} [Monoid W]
    (ρ : RV0 O →* W)
    (hρ : isRVSet M₀ S {w : Fin 2 → RV0 O | ρ (w 0) = ρ (w 1)})
    {U V : Set (Fin k → RV0 O)} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hΦV : ∀ u ∈ U, Φ u ∈ V) {ω σ : (Fin k → RV0 O) → W}
    (hω : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧
      ρ (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hσ : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
      ρ (w (.inr 0)) = σ (w ∘ Sum.inl)})
    (hωrep : ∀ u ∈ U, ∃ s, ρ s = ω u) (hσrep : ∀ v ∈ V, ∃ t, ρ t = σ v) :
    isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧
      ω (w ∘ Sum.inl) = σ (Φ (w ∘ Sum.inl)) * ρ (w (.inr 0))} := by
  let I := (Fin k ⊕ Fin 1) ⊕ (Fin k ⊕ Fin 3)
  have h1 := mixedPred_of_isRVSet (I := Empty ⊕ Empty) hΦ
    (Sum.elim (fun i => (.inl (.inl i) : I)) fun i => .inr (.inl i))
  have h2 := mixedPred_of_isRVSet (I := Empty ⊕ Empty) hω
    (Sum.elim (fun i => (.inl (.inl i) : I)) fun _ => .inr (.inr 0))
  have h3 := mixedPred_of_isRVSet (I := Empty ⊕ Empty) hσ
    (Sum.elim (fun i => (.inr (.inl i) : I)) fun _ => .inr (.inr 1))
  have h4 := mixedPred_of_isRVSet (I := Empty ⊕ Empty) (isRVSet_mul (S := S) (I := Fin 3) 0 1 2)
    (![.inr (.inr 1), .inl (.inr 0), .inr (.inr 2)] : Fin 3 → I)
  have h5 := mixedPred_of_isRVSet (I := Empty ⊕ Empty)
    hρ (![.inr (.inr 0), .inr (.inr 2)] : Fin 2 → I)
  have hgraph := ((h1.and h2).and (h3.and (h4.and h5))).exists_mixed
    (Y := Empty) (Z := Fin k ⊕ Fin 3)
  refine Section4.isRVSet_of_mixedPred (hgraph.congr fun _ w => ?_)
  constructor
  · rintro ⟨_, z, ⟨⟨hu, hz⟩, -, hs⟩, ⟨-, ht⟩, hp, he⟩
    have hz' : (fun i => z (.inl i)) = Φ (w ∘ Sum.inl) := hz
    refine ⟨hu, ?_⟩
    have hs' : ρ (z (.inr 0)) = ω (w ∘ Sum.inl) := hs
    have ht' : ρ (z (.inr 1)) = σ (fun i => z (.inl i)) := ht
    have hp' : z (.inr 2) = z (.inr 1) * w (.inr 0) := hp
    have he' : ρ (z (.inr 0)) = ρ (z (.inr 2)) := he
    rw [← hs', he', hp', map_mul, ht', hz']
  · rintro ⟨hu, he⟩
    obtain ⟨s, hs⟩ := hωrep _ hu
    obtain ⟨t, ht⟩ := hσrep _ (hΦV _ hu)
    refine ⟨Empty.elim, Sum.elim (Φ (w ∘ Sum.inl)) ![s, t, t * w (.inr 0)],
      ⟨⟨hu, rfl⟩, hu, hs⟩, ⟨hΦV _ hu, ht⟩, rfl, ?_⟩
    change ρ s = ρ (t * w (.inr 0))
    rw [hs, map_mul, ht]
    exact he

/-- **Lemma 4.20 for a morphism of `μRV[k]` between objects with the identity labels.** For a
lift `Fs` (a definable map of `VF^k` that `rv`-contracts to `Fm` on `U♯`), outside a definable
set `B` of `RV`-dimension `< k`, at every `a ∈ u♯` the map `Fs` has a `VF`-Jacobian `J` with
`ω(u) = σ(Fm(u)) · rv(J)`, i.e. `L ω = L σ ∘ Fs · rv(jcb_VF Fs)` on `L(U ∖ B)`. -/
theorem MuRVObject.Hom.lift_jacobian {S : SortedSubstructure M₀}
    (laws : OrdinaryRVProjectionLaws M₀) (tsmooth : TorsorGenericSmoothness O M₀)
    (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : ℕ} {U V : Set (Fin k → RV0 O)} {hU : isRVSet M₀ S U} {hV : isRVSet M₀ S V}
    {hUnz : ∀ x ∈ U, ∀ i, x i ≠ 0} {hVnz : ∀ x ∈ V, ∀ i, x i ≠ 0}
    {ω σ : (Fin k → RV0 O) → RV0 O} {hωnz : ∀ x ∈ U, ω x ≠ 0} {hσnz : ∀ x ∈ V, σ x ≠ 0}
    {hω : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ U ∧ w (.inr 0) = ω (w ∘ Sum.inl)}}
    {hσ : isRVSet M₀ S
      {w : Fin k ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧ w (.inr 0) = σ (w ∘ Sum.inl)}}
    (Fm : (MuRVObject.ofSet U hU hUnz ω hωnz hω).Hom (MuRVObject.ofSet V hV hVnz σ hσnz hσ))
    (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hlift : ∀ (a : Fin k → K) (h : rv O ∘ a ∈ U),
      rv O ∘ Fs a = (Fm.toEquiv ⟨rv O ∘ a, h⟩).val) :
    ∃ B : Set (Fin k → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∀ (a : Fin k → K) (h : rv O ∘ a ∈ U), rv O ∘ a ∉ B →
        ∃ J : K, HasVFJacobianAt Fs a J ∧
          ω (rv O ∘ a) = σ (Fm.toEquiv ⟨rv O ∘ a, h⟩).val * rv O J := by
  classical
  -- Extend the bijection on the tags to a total tuple map.
  set Φ : (Fin k → RV0 O) → Fin k → RV0 O := fun u =>
    if h : u ∈ U then (Fm.toEquiv ⟨u, h⟩).val else 1
  have hΦU : ∀ (u : Fin k → RV0 O) (h : u ∈ U), Φ u = (Fm.toEquiv ⟨u, h⟩).val :=
    fun u h => dite_eq_left h
  have hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)} :=
    (Section4.definable_totalized_rvGraph (fun x => (Fm.toEquiv x).val) Φ
      (fun x => hΦU x.val x.property)).mp Fm.definable
  have hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0 := fun u h i => by
    rw [hΦU u h]
    exact hVnz _ (Fm.toEquiv ⟨u, h⟩).property i
  have hΦV u (hu : u ∈ U) : Φ u ∈ V := (hΦU u hu).symm ▸ (Fm.toEquiv ⟨u, hu⟩).property
  have hrel := Section4.isRVSet_liftFormRelation (W := RV0 O) (MonoidHom.id (RV0 O))
    (IntegrationTCVF.Section3.isRVSet_eq (S := S) (I := Fin 2) 0 1) hΦ hΦV hω hσ
    (fun u _ => ⟨ω u, rfl⟩) (fun v _ => ⟨σ v, rfl⟩)
  obtain ⟨B₀, hB₀, hB₀k, hgen⟩ := Fm.generic
  have hcorr : FormedSet.correspondence (MuRVObject.ofSet U hU hUnz ω hωnz hω).data
      (MuRVObject.ofSet V hV hVnz σ hσnz hσ).data Fm.toEquiv =
      range fun x : U => (x.val, Φ x.val) := by
    unfold FormedSet.correspondence
    congr 1
    funext x
    rw [hΦU x.val x.property]
    rfl
  have hformJ : ∀ u ∈ U, u ∉ B₀ → ∃ J : Residue O,
      HasNormalizedJacobian O (range fun x : U => (x.val, Φ x.val)) u (Φ u) J ∧
        ω u = σ (Φ u) * rvJacobian O u (Φ u) J := fun u h hB => by
    obtain ⟨J, hJ, hform⟩ := hgen ⟨u, h⟩ hB
    rw [hcorr] at hJ
    rw [hΦU u h]
    exact ⟨J, hJ, hform⟩
  have hlift' : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a) := fun a h =>
    (hlift a h).trans (hΦU _ h).symm
  obtain ⟨hBdef, hBk, hgood⟩ := Section4.lemma_4_20 laws tsmooth T separate rdi hF
    hU hUnz Φ hΦ hΦnz (fun u r => ω u = σ (Φ u) * r) hrel
    (fun u hu he => hωnz u hu (he.trans (mul_zero (σ (Φ u)))))
    hB₀ hB₀k hformJ Fs hFs hlift'
  refine ⟨_, hBdef, hBk, fun a h hB => ?_⟩
  obtain ⟨J, hJ, he⟩ := hgood a h hB
  have he' : ω (rv O ∘ a) = σ (Φ (rv O ∘ a)) * rv O J := he
  rw [hΦU _ h] at he'
  exact ⟨J, hJ, he'⟩

end Canonical

end IntegrationTCVF.Section4
