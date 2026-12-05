module

public import TCVFSection4.LiftMorphisms
import all Section3.TorsorRegularity

/-!
# The `|Γ|`-Jacobian of lifts of definable bijections

For a definable map `Φ` of a definable set `U ⊆ (RV^×)^k` and a map `F♯` of `VF^k` with a
definable graph that `rv`-contracts to `Φ` on `U^♯`:

* `rvDimLT_gammaBadSet`: outside a definable set of `RV`-dimension less than `k`, every
  `VF`-Jacobian `J` of `F♯` at a point of `u^♯` has `|J| ≤ |jcb_Γ Φ(u)|` (the first paper's
  Corollary 3.32 in the chart of Lemma 4.20, `exists_chartPoint`: the partial derivatives are
  `d_i / c_j · X_ij` with `X_ij ∈ O`).
* `exists_gammaJacobian_eq`: for a definable bijection `Φ : U → V` and a lift `F♯` (a definable
  bijection of `U^♯` onto `V^♯`), outside a set of `RV`-dimension less than `k` and a set of
  `VF`-dimension less than `k`, every `VF`-Jacobian `J` of `F♯` has `|J| = |jcb_Γ Φ(u)|` (the bound
  for `F♯` and for its inverse, `liftInverse`, and the Jacobian of the inverse at regular points).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section4

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 IntegrationTCVF.Section2 IntegrationTCVF.Section3 FirstOrder
  FirstOrder.Language Set

universe u

section Values

variable {K : Type u} [Field K] {O : ValuationSubring K}

/-- Squares are strictly monotone on the value group with zero. -/
theorem valueGroup_mul_self_lt {a b : O.ValueGroup} (h : a < b) : a * a < b * b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using mul_pos (zero_lt_iff.mpr (ne_of_gt h)) (zero_lt_iff.mpr (ne_of_gt h))
  · exact mul_lt_mul'' h h zero_le zero_le

theorem valueGroup_lt_iff_mul_self_lt {a b : O.ValueGroup} : a < b ↔ a * a < b * b :=
  ⟨valueGroup_mul_self_lt, fun h => lt_of_not_ge fun hba => not_lt.mpr (mul_le_mul' hba hba) h⟩

/-- The `|Γ|`-Jacobian is the unsigned value of `Π v / Π u`. -/
theorem absGammaJacobian_eq {k : ℕ} (u v : Fin k → RV0 O) :
    absGammaJacobian O u v = unsignedValue O ((∏ i, v i) / ∏ i, u i) := by
  rw [absGammaJacobian, map_div₀ (G₀ := RV0 O) (G₀' := O.ValueGroup), map_prod, map_prod,
    div_eq_mul_inv, mul_comm]

end Values

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)] {L : Language.{u, u}} [L.Structure K] [L.Structure (Residue O)]
  {E : Type u} {P : E → RV0 O → RV0 O}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

attribute [local instance] Preorder.topology

omit hO in
/-- For a nonzero `s`, `|s| < |t|` exactly when `s²` and `t²` are positive and `|s²| < |t²|`. -/
theorem unsignedValue_lt_iff_sq {s t : RV0 O} (hs : s ≠ 0) :
    unsignedValue O s < unsignedValue O t ↔ IsPositiveRV O (s * s) ∧ IsPositiveRV O (t * t) ∧
      unsignedValue O (s * s) < unsignedValue O (t * t) := by
  rw [map_mul, map_mul, ← valueGroup_lt_iff_mul_self_lt]
  constructor
  · intro h
    have ht : t ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    exact ⟨isPositiveRV_mul_self O hs, isPositiveRV_mul_self O ht, h⟩
  · exact fun h => h.2.2

/-- **Comparing a value with the `|Γ|`-Jacobian is definable**: the triples `(u, v, t)` of
nonzero `u`, `v` with `|jcb_Γ (u, v)| < |t|`. -/
theorem isRVSet_absGammaJacobian_lt {S : SortedSubstructure M₀} {k : ℕ} :
    isRVSet M₀ S {w : Fin k ⊕ (Fin k ⊕ Fin 1) → RV0 O |
      (∀ i, w (.inl i) ≠ 0) ∧ (∀ i, w (.inr (.inl i)) ≠ 0) ∧
        absGammaJacobian O (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) <
          unsignedValue O (w (.inr (.inr 0)))} := by
  classical
  -- auxiliary coordinates: `1`, `Π u`, `Π v`, `r = Π v / Π u`, `r²`, `t²`
  let I := (Fin k ⊕ (Fin k ⊕ Fin 1)) ⊕ Fin 6
  let x (j : Fin 6) : I := .inr j
  have hnz : isRVSet M₀ S {w : I → RV0 O | (∀ i, w (.inl (.inl i)) ≠ 0) ∧
      ∀ i, w (.inl (.inr (.inl i))) ≠ 0} := by
    have h₁ := isRVSet_iInter fun i : Fin k => isRVSet_compl
      (isRVSet_eq_param (S := S) (I := I) (.inl (.inl i)) 0 (zero_mem_base (S := S)))
    have h₂ := isRVSet_iInter fun i : Fin k => isRVSet_compl
      (isRVSet_eq_param (S := S) (I := I) (.inl (.inr (.inl i))) 0 (zero_mem_base (S := S)))
    convert isRVSet_inter h₁ h₂ using 1
    ext w
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
  have h1 : isRVSet M₀ S {w : I → RV0 O | w (x 0) = 1} :=
    isRVSet_eq_param _ _ (one_mem_base (S := S))
  have hp := isRVSet_mul_prod (S := S) (I := I) k (fun i => .inl (.inl i)) (x 0) (x 1)
  have hq := isRVSet_mul_prod (S := S) (I := I) k (fun i => .inl (.inr (.inl i))) (x 0) (x 2)
  have hr := isRVSet_div (S := S) (I := I) (x 2) (x 1) (x 3)
  have hr2 := isRVSet_mul (S := S) (I := I) (x 3) (x 3) (x 4)
  have ht2 := isRVSet_mul (S := S) (I := I) (.inl (.inr (.inr 0))) (.inl (.inr (.inr 0))) (x 5)
  have hlt := isRVSet_pos_unsignedValue_lt (S := S) (I := I) (x 4) (x 5)
  have hall := isRVSet_inter hnz (isRVSet_inter h1 (isRVSet_inter hp (isRVSet_inter hq
    (isRVSet_inter hr (isRVSet_inter hr2 (isRVSet_inter ht2 hlt))))))
  have h := ((mixedPred_of_isRVSet (I := Empty ⊕ Empty) hall id).exists_mixed (Y := Empty)
    (Z := Fin 6))
  refine isRVSet_of_mixedPred (h.congr fun v w => ?_)
  constructor
  · rintro ⟨_, z, ⟨hu, hv⟩, h0, hpz, hqz, hrz, hr2z, ht2z, hpos1, hpos2, hltz⟩
    simp only [Set.mem_ofPred_eq, Function.comp, id, Sum.elim_inl, Sum.elim_inr, x] at hu hv h0 hpz
    simp only [Set.mem_ofPred_eq, Function.comp, id, Sum.elim_inl, Sum.elim_inr, x] at hqz hrz hr2z
    simp only [Set.mem_ofPred_eq, Function.comp, id, Sum.elim_inl, Sum.elim_inr, x] at ht2z hltz
    refine ⟨hu, hv, ?_⟩
    rw [absGammaJacobian_eq, valueGroup_lt_iff_mul_self_lt, ← map_mul, ← map_mul]
    rw [h0, one_mul (M := RV0 O)] at hpz hqz
    rw [hr2z, hrz, hpz, hqz, ht2z] at hltz
    exact hltz
  · rintro ⟨hu, hv, hlt'⟩
    have hp0 : (∏ i, w (.inl i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
    have hq0 : (∏ i, w (.inr (.inl i))) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv i
    have hr0 : (∏ i, w (.inr (.inl i))) / (∏ i, w (.inl i)) ≠ 0 :=
      div_ne_zero (G₀ := RV0 O) hq0 hp0
    rw [absGammaJacobian_eq] at hlt'
    obtain ⟨hpos1, hpos2, hlt2⟩ := (unsignedValue_lt_iff_sq hr0).mp hlt'
    refine ⟨Empty.elim, ![1, ∏ i, w (.inl i), ∏ i, w (.inr (.inl i)),
      (∏ i, w (.inr (.inl i))) / (∏ i, w (.inl i)),
      (∏ i, w (.inr (.inl i))) / (∏ i, w (.inl i)) *
        ((∏ i, w (.inr (.inl i))) / (∏ i, w (.inl i))),
      w (.inr (.inr 0)) * w (.inr (.inr 0))], ⟨hu, hv⟩, rfl, ?_, ?_, rfl, rfl, rfl,
        hpos1, hpos2, hlt2⟩
    · exact (one_mul (M := RV0 O) (∏ i, w (.inl i))).symm
    · exact (one_mul (M := RV0 O) (∏ i, w (.inr (.inl i)))).symm

/-- The set of `u ∈ U` over which `F♯` has, at some point of `u^♯`, a `VF`-Jacobian of value
larger than the `|Γ|`-Jacobian of `Φ` at `u`. -/
def gammaBadSet {k : ℕ} (U : Set (Fin k → RV0 O)) (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (Fs : (Fin k → K) → Fin k → K) : Set (Fin k → RV0 O) :=
  {u | u ∈ U ∧ ∃ a : Fin k → K, rv O ∘ a = u ∧
    ∃ J : K, HasVFJacobianAt Fs a J ∧ absGammaJacobian O u (Φ u) < unsignedValue O (rv O J)}

/-- **The `|Γ|`-bad set is definable.** -/
theorem isRVSet_gammaBadSet {S : SortedSubstructure M₀} {F : OrderedFieldTerms L}
    (hF : InterpretsOrderedFieldTerms (A := K) F) {k : ℕ} {U : Set (Fin k → RV0 O)}
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (Φ : (Fin k → RV0 O) → Fin k → RV0 O)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0) (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl))) :
    isRVSet M₀ S (gammaBadSet U Φ Fs) := by
  have hlt : isRVSet M₀ S {w : Fin k ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ U ∧
        absGammaJacobian O (w ∘ Sum.inl) (Φ (w ∘ Sum.inl)) < unsignedValue O (w (.inr 0))} := by
    let I := (Fin k ⊕ Fin 1) ⊕ Fin k
    have hg := mixedPred_of_isRVSet (I := Empty ⊕ Empty) hΦ
      (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr : Fin k → I))
    have hlt := mixedPred_of_isRVSet (I := Empty ⊕ Empty)
      (Section4.isRVSet_absGammaJacobian_lt (S := S) (k := k))
      (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) :
        Fin k ⊕ (Fin k ⊕ Fin 1) → I)
    refine Section4.isRVSet_of_mixedPred
      (((hg.and hlt).exists_mixed (Y := Empty) (Z := Fin k)).congr fun _ w => ?_)
    constructor
    · rintro ⟨_, z, ⟨hu, hz⟩, -, -, h⟩
      exact ⟨hu, (show z = Φ (w ∘ Sum.inl) from hz) ▸ h⟩
    · rintro ⟨hu, h⟩
      exact ⟨Empty.elim, Φ (w ∘ Sum.inl), ⟨hu, rfl⟩, hUnz _ hu, hΦnz _ hu, h⟩
  have hj := Section4.mixedPred_exists_jacobian_rv hF hFs
    (Q := fun u r => u ∈ U ∧ absGammaJacobian O u (Φ u) < unsignedValue O r) hlt
  have h := Section4.isRVSet_exists_over_rv hj
  convert h using 1
  ext u
  exact ⟨fun ⟨hu, a, ha, J, hJ, h⟩ => ⟨a, ha, J, hJ, hu, h⟩,
    fun ⟨a, ha, J, hJ, hu, h⟩ => ⟨hu, a, ha, J, hJ, h⟩⟩

/-- **The `|Γ|`-Jacobian bound**: outside a set of `RV`-dimension less than `k`, every
`VF`-Jacobian `J` of `F♯` at a point of `u^♯` has `|J| ≤ |jcb_Γ Φ(u)|`. -/
theorem rvDimLT_gammaBadSet {S : SortedSubstructure M₀}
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
    (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0) (Fs : (Fin k → K) → Fin k → K)
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a)) :
    RVDimLT O (gammaBadSet U Φ Fs) k := by
  refine rvDimLT_of_interior_eq_empty (by_contra fun hne => ?_)
  obtain ⟨u₀, c, d, W, g, x₁, hu₀U, hc, hd, -, hWnz, -, hval, -, hx₁W, hbadu, -, -, -,
    hpartials⟩ := exists_chartPoint laws tsmooth T separate rdi hF hU hUnz Φ hΦ hΦnz Fs hFs
      hlift (IntegrationTCVF.Section4.isRVSet_gammaBadSet hF hUnz Φ hΦ hΦnz Fs hFs)
      (fun u hu => hu.1)
      (nonempty_iff_ne_empty.mpr hne) (B₀ := ∅) (isRVSet_empty' (S := S)) (rvDimLT_empty O k)
  set u₁ := torChart O u₀ x₁ with hu₁
  obtain ⟨hu₁U, a, ha, J, ⟨D, hD, rfl⟩, hlt⟩ := hbadu
  obtain ⟨X, hX⟩ := hpartials a ha
  -- the partial derivatives are `d_i / c_j · X_ij`, so `det D = Π d / Π c · det X`
  have hDX : D = Matrix.of fun i j => d i / c j * (X i j : K) :=
    Matrix.ext fun i j => (hD i j).unique (hX i j).1
  have hdet : D.det = (∏ i, d i) * (∏ j, c j)⁻¹ * ((Matrix.of X).det : K) := by
    have h := det_scale d c (Matrix.of fun i j => ((X i j : O) : K))
    simp only [Matrix.of_apply] at h
    rw [hDX, h]
    congr 1
    rw [show ((Matrix.of X).det : K) = O.subtype (Matrix.of X).det from rfl, RingHom.map_det]
    rfl
  have hXle : O.valuation ((Matrix.of X).det : K) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (Matrix.of X).det.property
  -- the values of `u₁`, `Φ(u₁)` are those of `u₀`, `Φ(u₀)`
  have hu₁v : ∀ i, unsignedValue O (u₁ i) = O.valuation (c i) := fun i => by
    change unsignedValue O (u₀ i * residueRV O (x₁ i)) = _
    rw [map_mul, unsignedValue_residueRV_of_ne_zero O (hWnz x₁ hx₁W i), mul_one, ← hc i,
      unsignedValue_rv]
  have hΦv : ∀ i, unsignedValue O (Φ u₁ i) = O.valuation (d i) := fun i => by
    rw [hval x₁ hx₁W i, ← hd i, unsignedValue_rv]
  have hΓ : absGammaJacobian O u₁ (Φ u₁) = O.valuation ((∏ i, d i) * (∏ j, c j)⁻¹) := by
    rw [absGammaJacobian, map_mul, map_inv₀, map_prod, map_prod, mul_comm]
    simp only [hu₁v, hΦv]
  rw [unsignedValue_rv, hdet, map_mul, hΓ] at hlt
  exact not_le.mpr hlt (mul_le_of_le_one_right' hXle)

/-! ### Inverses -/

/-- The inverse of `F♯` on `V^♯`, extended by the identity. -/
@[expose]
def liftInverse {k : ℕ} (U V : Set (Fin k → RV0 O)) (Fs : (Fin k → K) → Fin k → K) :
    (Fin k → K) → Fin k → K := by
  classical
  exact fun b => if rv O ∘ b ∈ V then Function.invFunOn Fs {a | rv O ∘ a ∈ U} b else b

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem liftInverse_spec {k : ℕ} {U V : Set (Fin k → RV0 O)} {Fs : (Fin k → K) → Fin k → K}
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V}) {b : Fin k → K} (hb : rv O ∘ b ∈ V) :
    rv O ∘ liftInverse U V Fs b ∈ U ∧ Fs (liftInverse U V Fs b) = b := by
  classical
  have h := hbij.surjOn hb
  simp only [liftInverse, ite_eq_left hb]
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem liftInverse_apply {k : ℕ} {U V : Set (Fin k → RV0 O)} {Fs : (Fin k → K) → Fin k → K}
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V}) {a : Fin k → K} (ha : rv O ∘ a ∈ U) :
    liftInverse U V Fs (Fs a) = a := by
  obtain ⟨h1, h2⟩ := liftInverse_spec hbij (hbij.mapsTo ha)
  exact hbij.injOn h1 ha h2

/-- The field tuples whose leading terms lie in a definable set are definable. -/
theorem mixedPred_rv_mem {S : SortedSubstructure M₀} {k : ℕ} {I R : Type}
    {A : Set (Fin k → RV0 O)} (hA : isRVSet M₀ S A) (f : Fin k → I) :
    MixedPred (O := O) (J := L) (P := P) S (I := I) (R := R) (fun v _ => rv O ∘ (v ∘ f) ∈ A) := by
  have h1 : MixedPred (O := O) (J := L) (P := P) S (I := I ⊕ Empty) (R := R ⊕ Fin k)
      (fun v t => (∀ l, t (.inr l) = rv O (v (.inl (f l)))) ∧ (fun l => t (.inr l)) ∈ A) :=
    (MixedPred.iInter fun l => mixedPred_rv_eq (Sum.inl (f l)) (Sum.inr l)).and
      (mixedPred_of_isRVSet hA Sum.inr)
  refine (h1.exists_mixed (Y := Empty) (Z := Fin k)).congr fun v t => ?_
  constructor
  · rintro ⟨_, z, hz, hA'⟩
    have e : (fun l => z l) = rv O ∘ (v ∘ f) := funext hz
    rw [← e]
    exact hA'
  · intro h
    exact ⟨Empty.elim, rv O ∘ (v ∘ f), fun l => rfl, h⟩

theorem mixedPred_graph_liftInverse {S : SortedSubstructure M₀} {k : ℕ}
    {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    {Fs : (Fin k → K) → Fin k → K}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V}) :
    MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = liftInverse U V Fs (v ∘ Sum.inl)) := by
  classical
  have hVl := mixedPred_rv_mem (R := Empty) hV (Sum.inl : Fin k → Fin k ⊕ Fin k)
  have hUr := mixedPred_rv_mem (R := Empty) hU (Sum.inr : Fin k → Fin k ⊕ Fin k)
  have hF := hFs.comap (I' := Fin k ⊕ Fin k) (R' := Empty) Sum.swap id
  have heq : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = v ∘ Sum.inl) :=
    (MixedPred.iInter fun l => MixedPred.eq_vf (Sum.inr l) (Sum.inl l)).congr fun _ _ =>
      ⟨fun h => funext h, fun h l => congrFun h l⟩
  refine ((hVl.and (hUr.and hF)).or (hVl.not.and heq)).congr fun v _ => ?_
  by_cases hb : rv O ∘ (v ∘ Sum.inl) ∈ V
  · constructor
    · rintro (⟨-, hu, hf⟩ | ⟨hn, -⟩)
      · have hf' : v ∘ Sum.inl = Fs (v ∘ Sum.inr) := hf
        rw [hf', liftInverse_apply hbij hu]
      · exact absurd hb hn
    · intro h
      obtain ⟨h1, h2⟩ := liftInverse_spec hbij hb
      exact Or.inl ⟨hb, h ▸ h1, (show v ∘ Sum.inl = Fs (v ∘ Sum.inr) by rw [h, h2])⟩
  · have e : liftInverse U V Fs (v ∘ Sum.inl) = v ∘ Sum.inl := by
      simp only [liftInverse, ite_eq_right hb]
    rw [e]
    exact ⟨fun h => h.elim (fun h => absurd h.1 hb) (fun h => h.2), fun h => Or.inr ⟨hb, h⟩⟩

/-- The inverse of `Φ` on `V`, extended by `1`. -/
@[expose]
def rvInverse {k : ℕ} (U V : Set (Fin k → RV0 O)) (Φ : (Fin k → RV0 O) → Fin k → RV0 O) :
    (Fin k → RV0 O) → Fin k → RV0 O := by
  classical
  exact fun v => if v ∈ V then Function.invFunOn Φ U v else 1

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvInverse_spec {k : ℕ} {U V : Set (Fin k → RV0 O)} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hΦ : BijOn Φ U V) {v : Fin k → RV0 O} (hv : v ∈ V) :
    rvInverse U V Φ v ∈ U ∧ Φ (rvInverse U V Φ v) = v := by
  classical
  have h := hΦ.surjOn hv
  simp only [rvInverse, ite_eq_left hv]
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rvInverse_apply {k : ℕ} {U V : Set (Fin k → RV0 O)} {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hΦ : BijOn Φ U V) {u : Fin k → RV0 O} (hu : u ∈ U) : rvInverse U V Φ (Φ u) = u := by
  obtain ⟨h1, h2⟩ := rvInverse_spec hΦ (hΦ.mapsTo hu)
  exact hΦ.injOn h1 hu h2

theorem isRVSet_graph_rvInverse {S : SortedSubstructure M₀} {k : ℕ} {U V : Set (Fin k → RV0 O)}
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)}) :
    isRVSet M₀ S {w : Fin k ⊕ Fin k → RV0 O |
      w ∘ Sum.inl ∈ V ∧ w ∘ Sum.inr = rvInverse U V Φ (w ∘ Sum.inl)} := by
  have h := isRVSet_precomp (M := M₀) (S := S) (Sum.swap : Fin k ⊕ Fin k → Fin k ⊕ Fin k) hΦ
  convert h using 1
  ext w
  change (w ∘ Sum.inl ∈ V ∧ w ∘ Sum.inr = rvInverse U V Φ (w ∘ Sum.inl)) ↔
    (w ∘ Sum.inr ∈ U ∧ w ∘ Sum.inl = Φ (w ∘ Sum.inr))
  constructor
  · rintro ⟨hv, he⟩
    obtain ⟨h1, h2⟩ := rvInverse_spec hΦb hv
    rw [he]
    exact ⟨h1, h2.symm⟩
  · rintro ⟨hu, he⟩
    rw [he]
    exact ⟨hΦb.mapsTo hu, (rvInverse_apply hΦb hu).symm⟩

/-! ### The `|Γ|`-Jacobian of a lift -/

/-- The preimage of an `RV`-small set under a definable injection is `RV`-small. -/
theorem rvDimLT_preimage_injOn {S : SortedSubstructure M₀} (laws : OrdinaryRVProjectionLaws M₀)
    (sat : RVCountableSaturation S) {k : ℕ} {U : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    (hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0) (hinj : InjOn Φ U) {X : Set (Fin k → RV0 O)}
    (hX : isRVSet M₀ S X) (hXk : RVDimLT O X k) :
    RVDimLT O {u | u ∈ U ∧ Φ u ∈ X} k := by
  let W : RVObject M₀ S k :=
    { arity := k
      carrier := U
      definable := hU
      label := fun u => Φ u.val
      graph := by
        have e : rvGraph (X := CanonicalSort O) (I := Fin k) (J := Fin k) (D := U)
            (fun u => Φ u.val) = {a | a .rv ∈ {w : Fin k ⊕ Fin k → RV0 O |
              w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)}} := by
          refine Set.ext fun a => ⟨?_, ?_⟩
          · rintro ⟨x, hx, he⟩
            exact ⟨hx ▸ x.property, he.symm.trans (congrArg Φ hx)⟩
          · rintro ⟨hu, he⟩
            exact ⟨⟨_, hu⟩, rfl, he.symm⟩
        rw [e]
        exact hΦ
      nonzero := fun u i => hΦnz u.val u.property i
      finiteFibers := fun y => (Set.finite_singleton y).preimage
        fun a _ b _ h => Subtype.ext (hinj a.property b.property h) }
  have h : RVDimLT O {x | ∃ h : x ∈ U, Φ x ∈ X} k :=
    rvDimLT_label_preimage_small laws sat W hX hXk
  exact RVDimLT.mono O h fun u hu => ⟨hu.1, hu.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The `|Γ|`-Jacobian of the inverse correspondence is the inverse. -/
theorem absGammaJacobian_swap {k : ℕ} (u v : Fin k → RV0 O) :
    absGammaJacobian O v u = (absGammaJacobian O u v)⁻¹ := by
  rw [absGammaJacobian, absGammaJacobian, mul_inv, inv_inv, mul_comm]

/-- The preimage of a definable set under a map with a definable graph is definable. -/
theorem isRVSet_preimage_graph {S : SortedSubstructure M₀} {k : ℕ} {U : Set (Fin k → RV0 O)}
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O}
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    {X : Set (Fin k → RV0 O)} (hX : isRVSet M₀ S X) :
    isRVSet M₀ S {u | u ∈ U ∧ Φ u ∈ X} := by
  have h := ((mixedPred_of_isRVSet (I := Empty ⊕ Empty) hΦ id).and
    (mixedPred_of_isRVSet (I := Empty ⊕ Empty) hX Sum.inr)).exists_mixed (Y := Empty) (Z := Fin k)
  refine isRVSet_of_mixedPred (h.congr fun _ u => ?_)
  constructor
  · rintro ⟨_, z, ⟨hu, hz⟩, hzX⟩
    have hz' : (fun i => z i) = Φ u := hz
    exact ⟨hu, hz' ▸ hzX⟩
  · rintro ⟨hu, hX'⟩
    exact ⟨Empty.elim, Φ u, ⟨hu, rfl⟩, hX'⟩

/-- **The `|Γ|`-Jacobian of a lift.** For a definable bijection `Φ : U → V` of sets of nonzero
tuples and a lift `F♯` (a definable bijection of `U^♯` onto `V^♯` that `rv`-contracts to `Φ`),
outside a definable set `B ⊆ U` of `RV`-dimension less than `k` and a definable set `N` of
`VF`-dimension less than `k` in the lift of `U`, every `VF`-Jacobian `J` of `F♯` at a point of
`u^♯` has `|J| = |jcb_Γ Φ(u)|` (the upper bound for `F♯` and for its inverse, and the Jacobian of
the inverse at the regular points). -/
theorem exists_gammaJacobian_eq {S : SortedSubstructure M₀} (Idim : MuVFInputs S)
    (laws : OrdinaryRVProjectionLaws M₀)
    (tsmooth : TorsorGenericSmoothness O M₀) (T : RVValueSection O)
    (separate : ∀ {I : Type} [Finite I] (D : Set (I → RV0 O)), isRVSet M₀ S D →
      SeparatedSets (fun _ => True) (fun _ => True)
        {w : (I → O.ValueGroupˣ) × (I → Residue O) | (fun i => T.join (w.1 i) (w.2 i)) ∈ D})
    (rdi : ResidueDifferentialInputs (L := L) O P)
    {F : OrderedFieldTerms L} (hF : InterpretsOrderedFieldTerms (A := K) F)
    {k : ℕ} {U V : Set (Fin k → RV0 O)} (hU : isRVSet M₀ S U) (hV : isRVSet M₀ S V)
    (hUnz : ∀ u ∈ U, ∀ i, u i ≠ 0) (hVnz : ∀ v ∈ V, ∀ i, v i ≠ 0)
    {Φ : (Fin k → RV0 O) → Fin k → RV0 O} (hΦb : BijOn Φ U V)
    (hΦ : isRVSet M₀ S
      {w : Fin k ⊕ Fin k → RV0 O | w ∘ Sum.inl ∈ U ∧ w ∘ Sum.inr = Φ (w ∘ Sum.inl)})
    {Fs : (Fin k → K) → Fin k → K}
    (hFs : MixedPred (O := O) (J := L) (P := P) S (I := Fin k ⊕ Fin k) (R := Empty)
      (fun v _ => v ∘ Sum.inr = Fs (v ∘ Sum.inl)))
    (hbij : BijOn Fs {a | rv O ∘ a ∈ U} {b | rv O ∘ b ∈ V})
    (hlift : ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ Fs a = Φ (rv O ∘ a)) :
    ∃ B : Set (Fin k → RV0 O), isRVSet M₀ S B ∧ RVDimLT O B k ∧
      ∃ N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin k))),
        SortedDefinableOver M₀ S.carrier N ∧ VFDimLT N k ∧
        ∀ a : Fin k → K, rv O ∘ a ∈ U → rv O ∘ a ∉ B → mixedPoint a (rv O ∘ a) ∉ N →
          ∀ J : K, HasVFJacobianAt Fs a J →
            unsignedValue O (rv O J) = absGammaJacobian O (rv O ∘ a) (Φ (rv O ∘ a)) := by
  have sat : RVCountableSaturation S :=
    IntegrationTCVF.Section4.MuVFInputs.rvCountableSaturation Idim
  classical
  have hΦnz : ∀ u ∈ U, ∀ i, Φ u i ≠ 0 := fun u hu => hVnz _ (hΦb.mapsTo hu)
  -- the inverses
  set Gs := liftInverse U V Fs with hGsdef
  set Φi := rvInverse U V Φ with hΦidef
  have hGs := mixedPred_graph_liftInverse hU hV hFs hbij
  have hΦi := isRVSet_graph_rvInverse hΦb hΦ
  have hΦinz : ∀ v ∈ V, ∀ i, Φi v i ≠ 0 := fun v hv => hUnz _ (rvInverse_spec hΦb hv).1
  have hGlift : ∀ b, rv O ∘ b ∈ V → rv O ∘ Gs b = Φi (rv O ∘ b) := fun b hb => by
    obtain ⟨h1, h2⟩ := liftInverse_spec hbij hb
    have e : Φ (rv O ∘ Gs b) = rv O ∘ b := by rw [← hlift _ h1, h2]
    rw [← e]
    exact (rvInverse_apply hΦb h1).symm
  -- the exceptional set of `RV`-dimension less than `k`
  have hB₁ := rvDimLT_gammaBadSet laws tsmooth T separate rdi hF hU hUnz Φ hΦ hΦnz Fs hFs hlift
  have hB₁d := IntegrationTCVF.Section4.isRVSet_gammaBadSet hF hUnz Φ hΦ hΦnz Fs hFs
  have hB₂ := rvDimLT_gammaBadSet laws tsmooth T separate rdi hF hV hVnz Φi hΦi hΦinz Gs hGs
    hGlift
  have hB₂d := IntegrationTCVF.Section4.isRVSet_gammaBadSet hF hVnz Φi hΦi hΦinz Gs hGs
  have hB₂'d := isRVSet_preimage_graph hΦ hB₂d
  have hBd : isRVSet M₀ S (gammaBadSet U Φ Fs ∪ {u | u ∈ U ∧ Φ u ∈ gammaBadSet V Φi Gs}) :=
    SortedDefinableOver.union hB₁d hB₂'d
  refine ⟨_, hBd, rvDimLT_union laws hB₁d hB₂'d hB₁
    (rvDimLT_preimage_injOn laws sat hU hΦ hΦnz hΦb.injOn hB₂d hB₂), ?_⟩
  -- the exceptional set of `VF`-dimension less than `k`: non-regular points
  set Ψ := liftEssential hU hV hUnz hVnz hFs hΦ hbij hlift with hΨdef
  obtain ⟨NR, hNR, hNRk, hreg⟩ := Idim.reg Ψ
  obtain ⟨RS, hRS, hRSk, hregS⟩ := Idim.reg Ψ.symm
  obtain ⟨hPd, hPk⟩ := Ψ.vfDimLT_preimage Idim.toVFDimensionInputs hRS hRSk
  refine ⟨_, hNR.union hPd, Idim.union hNR hPd hNRk hPk, fun a ha haB haN J hJ => ?_⟩
  set u := rv O ∘ a with hu
  have hx : mixedPoint a u ∈ Ψ.domain := (mem_idLift_iff hU hUnz _).mpr ⟨ha, rfl⟩
  set x : Ψ.domain := ⟨_, hx⟩ with hxdef
  -- the upper bound for `F♯`
  have h1 : unsignedValue O (rv O J) ≤ absGammaJacobian O u (Φ u) :=
    not_lt.mp fun hlt => haB (Or.inl ⟨ha, a, rfl, J, hJ, hlt⟩)
  -- the Jacobian of the inverse at `F♯(a)`
  have hxreg : Ψ.IsRegularAt x := hreg x fun h => haN (Or.inl h)
  have hyreg : Ψ.symm.IsRegularAt ⟨(Ψ.equiv x).val, (Ψ.equiv x).2⟩ :=
    hregS _ fun h => haN (Or.inr ⟨hx, h⟩)
  obtain ⟨Dm, -, hJ₀⟩ := EssentialBijection.hasVFJacobian_of_isRegularAt _ hxreg
  have hJe : J = Dm.det := EssentialBijection.ofInjOn_jacobian_eq _ _ _ _ _ _ _ hJ₀ hJ
  obtain ⟨hJs, hJ0⟩ := Ψ.hasVFJacobian_symm x (hJe ▸ hJ₀) hyreg
  have hFa : (Ψ.equiv x).val .vf = Fs a := by
    rw [liftEssential_equiv_val]
    rfl
  have hGJ : HasVFJacobianAt Gs (Fs a) J⁻¹ := by
    obtain ⟨U', g₀, hU', hyU', hval, D₀, hD₀, hdet⟩ := hJs
    have heq : EqOn g₀ Gs U' := fun b' hb' => by
      obtain ⟨h, -, hv⟩ := hval b' hb'
      set z := Ψ.symm.equiv ⟨_, h⟩ with hz
      have hzz : (Ψ.equiv z).val = mixedPoint b' ((Ψ.equiv x).val .rv) :=
        congrArg Subtype.val (Ψ.equiv.apply_symm_apply _)
      rw [liftEssential_equiv_val] at hzz
      have hzU := (mem_idLift_iff hU hUnz _).mp z.property
      have hb' : Fs (z.val .vf) = b' := congrArg (fun p => p .vf) hzz
      rw [← hv]
      change z.val .vf = Gs b'
      rw [← hb', hGsdef, liftInverse_apply hbij (by rw [hzU.2]; exact hzU.1)]
    have hyU'' : Fs a ∈ U' := hFa ▸ hyU'
    refine ⟨D₀, fun i j => ?_, hdet⟩
    have h := hD₀ i j
    rw [hFa] at h
    exact hasOrderDerivativeAt_partial_congr hU' hyU'' heq h
  -- the upper bound for the inverse
  have h2 : unsignedValue O (rv O J⁻¹) ≤ absGammaJacobian O (Φ u) u := by
    refine not_lt.mp fun hlt => haB (Or.inr ⟨ha, hΦb.mapsTo ha, Fs a, hlift a ha, J⁻¹, hGJ, ?_⟩)
    rw [hΦidef, rvInverse_apply hΦb ha]
    exact hlt
  rw [absGammaJacobian_swap, map_inv₀ (G₀ := K) (G₀' := RV0 O),
    map_inv₀ (G₀ := RV0 O) (G₀' := O.ValueGroup) (unsignedValue O)] at h2
  have hJv : unsignedValue O (rv O J) ≠ 0 := by
    rw [unsignedValue_rv]
    exact (map_ne_zero _).mpr hJ0
  exact le_antisymm h1 ((inv_le_inv₀ (zero_lt_iff.mpr hJv) (zero_lt_iff.mpr
    (fun h0 => by rw [h0, inv_zero] at h2; exact hJv (le_zero_iff.mp (inv_eq_zero.mp
      (le_zero_iff.mp h2) ▸ le_rfl))))).mp h2)

end IntegrationTCVF.Section4
