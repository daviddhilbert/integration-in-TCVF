module

public import TCVFSection3.MonomialJacobians
public import TCVFSection3.SetObjects
public import TCVFSection3.OrderDerivatives
public import TCVFSection3.Scaling
public import Section4.AffineLifts
public import Section4.IndependentRectangleMatches
import all Section2.ResidueTopology
import all Section4.CanonicalChartMaps

/-!
# The normalized Jacobian of a correspondence that is monomial along residue fibres

Let `φ` be a local function at `(u, w)` of a correspondence `C ⊆ RV^k × RV^k`, with normalized
partial derivatives `D` at `u`. Suppose that `u` and `w` are the values of monomial maps
`t ↦ c Π P(M)(t)` and `t ↦ c' Π P(M')(t)` at positive points `x`, `y`, and that `C` contains the
pairs of values at `x + z` and `y + A z` for every `z` of trivial value (in the additive notation
of the `F`-vector space of positive elements of `RV`). Then the normalized partial derivatives are
those of the composite monomial map: `D = ι(M' A M⁻¹)` (`normalizedPartials_eq_of_monomial`), so
the normalized Jacobian has the sign of `det M' · det A · det M`. Moving along the coordinate `j`
of `u` by a residue `s` is moving `x` by `M⁻¹ e_j log s`, which `C` sends to `w` moved by
`M' A M⁻¹ e_j log s`; the derivative at `s = 1` is read off with the first paper's
`PowerDerivatives` (Miller's theorem).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 IntegrationTCVF.Section2 Topology Filter

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-- The embedding of the residue field in `RV` is continuous at a nonzero residue. -/
theorem continuousAt_residueRV {r : Residue O} (hr : r ≠ 0) : ContinuousAt (residueRV O) r := by
  obtain ⟨b, hb⟩ := exists_nonzeroSignRegion_of_ne_zero hr
  have hc : ContinuousOn (residueRV O) (nonzeroSignRegion (X := Residue O) b) :=
    continuousOn_iff_continuous_domRestrict.mpr (residueRV_signed_isOpenEmbedding O b).continuous
  exact hc.continuousAt ((nonzeroSignRegion_open b).mem_nhds hb)

section Monomials

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))

omit hO [Field F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)] in
theorem positiveRVToRV0_sum {ι : Type*} (s : Finset ι) (a : ι → Additive (PositiveRV O)) :
    positiveRVToRV0 O (∑ i ∈ s, a i).toMul = ∏ i ∈ s, positiveRVToRV0 O (a i).toMul := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, toMul_zero]
    exact positiveRVToRV0_one O
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, toMul_add, positiveRVToRV0_mul, ih]

include hv in
/-- A positive residue is the image of an element of trivial value. -/
theorem exists_kernel_of_pos {s : Residue O} (hs : 0 < s) :
    ∃ t : Additive (PositiveRV O), v t = 0 ∧ positiveRVToRV0 O t.toMul = residueRV O s := by
  obtain ⟨t, ht⟩ := exists_positiveRV_of_positive O (isPositiveRV_residueRV_iff.mpr hs)
  refine ⟨Additive.ofMul t, ?_, ht⟩
  rw [hv, toMul_ofMul]
  have h1 : (positiveValueMap O t : O.ValueGroup) = 1 := by
    rw [positiveValueMap_coe, ht, unsignedValue_residueRV_of_ne_zero O hs.ne']
  have : positiveValueMap O t = 1 := Units.val_eq_one.mp h1
  rw [this, ofMul_one]

variable {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

include powers in
omit hO [Module F (Additive O.ValueGroupˣ)] in
/-- A monomial map at a positive point, in the additive coordinates of the positive part. -/
theorem scaledMonomial_codeTuple {m n : ℕ} (c : Fin m → RV0 O) (M : Matrix (Fin m) (Fin n) F)
    (t : Fin n → Additive (PositiveRV O)) (i : Fin m) :
    scaledMonomial O P c M 1 (codeTuple O t) i = c i * positiveRVToRV0 O (actRows M t i).toMul := by
  rw [scaledMonomial_one]
  congr 1
  unfold actRows
  rw [positiveRVToRV0_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (powers (M i j) (t j)).symm

end Monomials

/-- A function with a derivative in the order topology is continuous there. -/
theorem continuousAt_of_hasOrderDerivAt {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] {f : R → R} {d x : R}
    (hf : IntegrationTCVF.Section2.HasOrderDerivAt f d x) : ContinuousAt f x := by
  have ht := tendsto_value_of_hasOrderDerivAt hf
  have h0 : Tendsto (fun h => f (x + h)) (𝓝 0) (𝓝 (f x)) := by
    rw [← nhdsNE_sup_pure]
    refine ht.sup ?_
    simpa using tendsto_pure_nhds (fun h => f (x + h)) 0
  have hsub : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    have h : Tendsto (fun y : R => y - x) (𝓝 x) (𝓝 (x - x)) := tendsto_id.sub tendsto_const_nhds
    rwa [sub_self] at h
  have h := h0.comp hsub
  simpa [ContinuousAt, Function.comp_def] using h

section Signs

variable [Field F] [LinearOrder F] [Module F (Additive (PositiveRV O))]
  [Module F (Additive O.ValueGroupˣ)]
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  {s : Additive O.ValueGroupˣ →ₗ[F] Additive (PositiveRV O)} (hs : v.comp s = LinearMap.id)
  {P : F → RV0 O → RV0 O}
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))
  (pd : PowerDerivatives O P)

include hv hs in
omit [LinearOrder F] in
/-- An element of trivial value is the image of a positive residue. -/
theorem exists_residue_of_kernel {t : Additive (PositiveRV O)} (ht : v t = 0) :
    ∃ r : Residue O, 0 < r ∧ residueRV O r = positiveRVToRV0 O t.toMul := by
  have h := GeneralizedEuler.Section4.NormalRectangle.residueRV_kernel (hv := hv) (s := s) (hs := hs)
    (z := ⟨t, ht⟩)
  refine ⟨kernelResidue v ⟨t, ht⟩, ?_, h⟩
  refine isPositiveRV_residueRV_iff.mp ?_
  rw [h]
  exact positiveRVToRV0_pos O _

include hv hs powers in
omit [LinearOrder F] in
/-- `P(e)` of a positive residue, as a residue. -/
theorem power_residueRV {r : Residue O} (hr : 0 < r) (e : F) :
    P e (residueRV O r) = residueRV O (residuePower O P e r) := by
  obtain ⟨t, ht, htr⟩ := exists_kernel_of_pos hv hr
  have hpow := powers e t
  rw [htr] at hpow
  have hker : v (e • t) = 0 := by rw [map_smul, ht, smul_zero]
  obtain ⟨r', -, hr'⟩ := exists_residue_of_kernel hv hs hker
  unfold residuePower
  rw [← hpow, ← hr', rvResidue_residueRV]

include hv hs powers pd in
/-- **The normalized partial derivatives of a correspondence that is monomial along residue
fibres.** -/
theorem normalizedPartials_eq_of_monomial {k : ℕ}
    {C : Set ((Fin k → RV0 O) × (Fin k → RV0 O))} {u w : Fin k → RV0 O}
    {φ : (Fin k → RV0 O) → Fin k → RV0 O} (hloc : IsLocalFunctionAt O C u w φ)
    {D : Matrix (Fin k) (Fin k) (Residue O)} (hD : HasNormalizedPartials O φ u D)
    (c c' : Fin k → RV0 O) (hc : ∀ i, c i ≠ 0) (hc' : ∀ i, c' i ≠ 0)
    (M M' A : Matrix (Fin k) (Fin k) F) (hM : IsUnit M.det)
    (x y : Fin k → Additive (PositiveRV O))
    (hu : u = scaledMonomial O P c M 1 (codeTuple O x))
    (hw : w = scaledMonomial O P c' M' 1 (codeTuple O y))
    (hC : ∀ z : Fin k → Additive (PositiveRV O), (∀ b, v (z b) = 0) →
      (scaledMonomial O P c M 1 (codeTuple O (x + z)),
        scaledMonomial O P c' M' 1 (codeTuple O (y + actRows A z))) ∈ C) :
    D = (M' * A * M⁻¹).map pd.embed := by
  classical
  obtain ⟨U, V, hU, hV, huU, hwV, hmaps, hgraph⟩ := hloc
  have hu0 : ∀ i, u i ≠ 0 := fun i => by
    rw [hu, scaledMonomial_codeTuple powers]
    exact mul_ne_zero (hc i) (IsPositiveRV.ne_zero O (positiveRVToRV0_pos O _))
  have hw0 : ∀ i, w i ≠ 0 := fun i => by
    rw [hw, scaledMonomial_codeTuple powers]
    exact mul_ne_zero (hc' i) (IsPositiveRV.ne_zero O (positiveRVToRV0_pos O _))
  have hφu : φ u = w := by
    have h0 := hC 0 fun _ => map_zero v
    simp only [add_zero] at h0
    have hact : actRows A (0 : Fin k → Additive (PositiveRV O)) = 0 := by
      funext r
      simp [actRows]
    rw [hact, add_zero, ← hu, ← hw] at h0
    exact ((hgraph u huU w hwV).mp h0).symm
  ext a j
  -- the curve through `x` along the coordinate `j` of the labels
  let ρ : Residue O → Additive (PositiveRV O) := fun r =>
    if h : 0 < r then (exists_kernel_of_pos hv h).choose else 0
  have hρ (r : Residue O) (hr : 0 < r) :
      v (ρ r) = 0 ∧ positiveRVToRV0 O (ρ r).toMul = residueRV O r := by
    simp only [ρ, hr, ↓reduceDIte]
    exact (exists_kernel_of_pos hv hr).choose_spec
  let e (r : Residue O) : Fin k → Additive (PositiveRV O) := Pi.single j (ρ r)
  let z (r : Residue O) : Fin k → Additive (PositiveRV O) := actRows M⁻¹ (e r)
  have hz (r : Residue O) (hr : 0 < r) (b : Fin k) : v (z r b) = 0 := by
    simp only [z, actRows, map_sum, map_smul]
    refine Finset.sum_eq_zero fun c' _ => ?_
    by_cases hcj : c' = j
    · subst hcj
      simp [e, (hρ r hr).1]
    · simp [e, Pi.single_eq_of_ne hcj]
  have hMz (r : Residue O) : actRows M (z r) = e r := by
    simp only [z]
    rw [← actRows_mul, Matrix.mul_nonsing_inv M hM, actRows_one]
  have hEz (r : Residue O) : actRows M' (actRows A (z r)) = actRows (M' * A * M⁻¹) (e r) := by
    simp only [z]
    rw [← actRows_mul, ← actRows_mul]
  have he1 (r : Residue O) (hr : 0 < r) (i : Fin k) :
      positiveRVToRV0 O (e r i).toMul = residueRV O (Function.update (1 : Fin k → Residue O) j r i) := by
    by_cases hij : i = j
    · subst hij
      simp only [e, Pi.single_eq_same, Function.update_self]
      exact (hρ r hr).2
    · simp only [e, Pi.single_eq_of_ne hij, Function.update_of_ne hij, Pi.one_apply, residueRV_one,
        toMul_zero]
      exact positiveRVToRV0_one O
  -- the source curve is the normalized chart
  have hsrc (r : Residue O) (hr : 0 < r) :
      scaledMonomial O P c M 1 (codeTuple O (x + z r)) =
        normalizedChart O u (Function.update 1 j r) := by
    funext i
    rw [scaledMonomial_codeTuple powers]
    have hadd : actRows M (x + z r) i = actRows M x i + actRows M (z r) i := by
      simp [actRows, smul_add, Finset.sum_add_distrib]
    rw [hadd, toMul_add, positiveRVToRV0_mul, hMz, he1 r hr]
    refine (mul_assoc (c i) (positiveRVToRV0 O (actRows M x i).toMul) _).symm.trans ?_
    unfold normalizedChart
    congr 1
    rw [hu, scaledMonomial_codeTuple powers]
  -- the target curve
  let E := M' * A * M⁻¹
  let Tc : Residue O → Fin k → RV0 O := fun r a' => w a' * residueRV O (residuePower O P (E a' j) r)
  have htgt (r : Residue O) (hr : 0 < r) :
      scaledMonomial O P c' M' 1 (codeTuple O (y + actRows A (z r))) = Tc r := by
    funext a'
    rw [scaledMonomial_codeTuple powers]
    have hadd : actRows M' (y + actRows A (z r)) a' =
        actRows M' y a' + actRows M' (actRows A (z r)) a' := by
      simp [actRows, smul_add, Finset.sum_add_distrib]
    rw [hadd, toMul_add, positiveRVToRV0_mul, hEz]
    refine (mul_assoc (c' a') (positiveRVToRV0 O (actRows M' y a').toMul) _).symm.trans ?_
    have hw' : c' a' * positiveRVToRV0 O (actRows M' y a').toMul = w a' := by
      rw [hw, scaledMonomial_codeTuple powers]
    rw [hw']
    congr 1
    have hsum : actRows E (e r) a' = E a' j • ρ r := by
      simp only [actRows, e]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    rw [hsum, powers, (hρ r hr).2, power_residueRV hv hs powers hr]
  -- continuity of the two curves at `1`
  have hsrc_lim : Tendsto (fun r => normalizedChart O u (Function.update 1 j r)) (𝓝 1) (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    unfold normalizedChart
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self]
      have h1 : Tendsto (residueRV O) (𝓝 1) (𝓝 (residueRV O 1)) := continuousAt_residueRV one_ne_zero
      rw [residueRV_one] at h1
      have h2 := ((continuous_rv_mul (hu0 i)).tendsto 1).comp h1
      convert h2 using 2 <;> first | exact (mul_one (u i)).symm | rfl
    · simp only [Function.update_of_ne hij, Pi.one_apply, residueRV_one]
      exact tendsto_const_nhds.congr fun _ => (mul_one (u i)).symm
  have hpow_lim (f : F) : Tendsto (fun r => residueRV O (residuePower O P f r)) (𝓝 1) (𝓝 1) := by
    have hd := pd.deriv f
    rw [← hasOrderDerivAt_iff_hasOrderDerivativeAt] at hd
    have h1 : residuePower O P f 1 = 1 := by
      unfold residuePower
      rw [residueRV_one, power_one_eq powers]
      have h := rvResidue_residueRV O (1 : Residue O)
      rwa [residueRV_one] at h
    have hc := (continuousAt_of_hasOrderDerivAt hd).tendsto
    rw [h1] at hc
    have h2 := (continuousAt_residueRV one_ne_zero).tendsto.comp hc
    rw [residueRV_one] at h2
    exact h2
  have htgt_lim : Tendsto Tc (𝓝 1) (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun a' => ?_
    have h2 := ((continuous_rv_mul (hw0 a')).tendsto 1).comp (hpow_lim (E a' j))
    convert h2 using 2 <;> first | exact (mul_one (w a')).symm | rfl
  -- the local function agrees with the target curve near `1`
  have hev : ∀ᶠ r in 𝓝 (1 : Residue O),
      rvResidue O (φ (normalizedChart O u (Function.update 1 j r)) a / φ u a) =
        residuePower O P (E a j) r := by
    filter_upwards [Ioi_mem_nhds (one_pos : (0 : Residue O) < 1), hsrc_lim (hU.mem_nhds huU),
      htgt_lim (hV.mem_nhds hwV)] with r hr hrU hrV
    have hmem := hC (z r) (hz r hr)
    rw [hsrc r hr, htgt r hr] at hmem
    have hφ := (hgraph _ hrU _ hrV).mp hmem
    rw [← hφ, hφu]
    change rvResidue O (w a * residueRV O (residuePower O P (E a j) r) / w a) = _
    rw [rv_mul_div_cancel_left O (hw0 a), rvResidue_residueRV]
  have h1 := hD a j
  rw [← hasOrderDerivAt_iff_hasOrderDerivativeAt] at h1
  have h2 := pd.deriv (E a j)
  rw [← hasOrderDerivAt_iff_hasOrderDerivativeAt] at h2
  exact (hasOrderDerivAt_congr_nhds h1 hev).unique h2

end Signs

end IntegrationTCVF.Section3
