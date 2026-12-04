module

public import TCVFSection3.Remark312
public import TCVFSection3.Restriction

/-!
# Translating the labels of an isomorphism

Multiplying the first coordinate of the labels by a nonzero `t` is a homeomorphism of `RV^{k+1}`
(`continuous_translateLabel`), and it does not change the normalized partial derivatives of a
local function. So an isomorphism `F : (U, ω) → (V, σ)` of `μΓRV[k+1]` between objects with the
constant volume forms `vrv(t)` and `vrv(s)` is also an isomorphism between their translates
`(tU, 1)` and `(sV, 1)` (`MuGammaRVObject.translate_isomorphic`): the `RV`-Jacobian is multiplied
by `t⁻¹ s`, which cancels the change of the volume forms.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section5 FirstOrder Set
open Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Multiplication by a nonzero leading term is a homeomorphism -/

section Homeomorph

set_option linter.style.haveILetI false

theorem rv_neg_one_mul_lt_iff {a b : RV0 O} :
    letI := rvLinearOrder O hO.out
    rv O (-1) * a < rv O (-1) * b ↔ b < a := by
  letI := rvLinearOrder O hO.out
  obtain ⟨x, rfl⟩ := rv_surjective O a
  obtain ⟨y, rfl⟩ := rv_surjective O b
  rw [← map_mul, ← map_mul, rv_lt_rv_iff O hO.out, rv_lt_rv_iff O hO.out, neg_one_mul,
    neg_one_mul, neg_lt_neg_iff]
  refine and_congr Iff.rfl ⟨fun h e => h ?_, fun h e => h ?_⟩
  · calc rv O (-x) = rv O (-1) * rv O x := by rw [← map_mul, neg_one_mul]
      _ = rv O (-1) * rv O y := by rw [e]
      _ = rv O (-y) := by rw [← map_mul, neg_one_mul]
  · symm
    calc rv O x = rv O (-1) * rv O (-x) := by rw [← map_mul, neg_one_mul, neg_neg]
      _ = rv O (-1) * rv O (-y) := by rw [e]
      _ = rv O y := by rw [← map_mul, neg_one_mul, neg_neg]

theorem continuous_rv_neg_one_mul : Continuous (fun a : RV0 O => rv O (-1) * a) := by
  letI := rvLinearOrder O hO.out
  haveI : OrderTopology (RV0 O) := ⟨rfl⟩
  have hmono : StrictMono (fun a : RV0 O => OrderDual.toDual (rv O (-1) * a)) :=
    fun a b h => OrderDual.toDual_lt_toDual.mpr (rv_neg_one_mul_lt_iff.mpr h)
  have hsurj : Function.Surjective (fun a : RV0 O => OrderDual.toDual (rv O (-1) * a)) :=
    fun b => ⟨rv O (-1) * OrderDual.ofDual b, by
      change OrderDual.toDual (rv O (-1) * (rv O (-1) * OrderDual.ofDual b)) = b
      rw [rv_neg_one_mul_mul]
      rfl⟩
  exact continuous_ofDual.comp (hmono.orderIsoOfSurjective _ hsurj).continuous

theorem continuous_rv_mul_of_pos {c : RV0 O} (hc : letI := rvLinearOrder O hO.out; 0 < c) :
    Continuous (fun a : RV0 O => c * a) := by
  letI := rvLinearOrder O hO.out
  haveI : OrderTopology (RV0 O) := ⟨rfl⟩
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hsurj : Function.Surjective (fun a : RV0 O => c * a) := fun b =>
    ⟨c⁻¹ * b, (mul_assoc c c⁻¹ b).symm.trans
      ((congrArg (· * b) (mul_inv_cancel₀ (G₀ := RV0 O) hc0)).trans (one_mul (b : RV0 O)))⟩
  exact ((rv_mul_left_strictMono O hO.out hc).orderIsoOfSurjective _ hsurj).continuous

/-- Multiplication by a nonzero leading term is continuous. -/
theorem continuous_rv_mul {c : RV0 O} (hc : c ≠ 0) :
    Continuous (fun a : RV0 O => c * a) := by
  let _ := rvLinearOrder O hO.out
  rcases lt_or_gt_of_ne hc with h | h
  · -- `c = rv(-1) c'` with `c' > 0`
    have hc' : 0 < rv O (-1) * c := by
      have h0 : rv O (-1) * (0 : RV0 O) = 0 := mul_zero (rv O (-1))
      have := (rv_neg_one_mul_lt_iff (a := 0) (b := c)).mpr h
      rwa [h0] at this
    have e : (fun a : RV0 O => c * a) =
        (fun a => rv O (-1) * a) ∘ fun a => (rv O (-1) * c) * a := by
      funext a
      simp only [Function.comp_apply]
      exact (rv_neg_one_mul_mul (c * a)).symm.trans
        (congrArg _ (mul_assoc (rv O (-1)) c a).symm)
    rw [e]
    exact continuous_rv_neg_one_mul.comp (continuous_rv_mul_of_pos hc')
  · exact continuous_rv_mul_of_pos h

end Homeomorph

/-! ### Translating labels -/

section Translate

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv_inv_mul_mul_aux {t : RV0 O} (ht : t ≠ 0) (a b : RV0 O) :
    t⁻¹ * (t * a * b) = a * b := by
  rw [mul_assoc t a b]
  exact inv_mul_cancel_left₀ (G₀ := RV0 O) ht _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv_inv_mul_mul_aux' {t : RV0 O} (ht : t ≠ 0) (a : RV0 O) : t⁻¹ * (t * a) = a :=
  inv_mul_cancel_left₀ (G₀ := RV0 O) ht a

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv0_inv_ne_zero {t : RV0 O} (ht : t ≠ 0) : t⁻¹ ≠ 0 := inv_ne_zero (G₀ := RV0 O) ht

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem rv0_mul_div_mul_left {s : RV0 O} (hs : s ≠ 0) (a b : RV0 O) :
    s * a / (s * b) = a / b := mul_div_mul_left a b hs

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem translateLabel_inv {k : ℕ} {t : RV0 O} (ht : t ≠ 0) (u : Fin (k + 1) → RV0 O) :
    translateLabel t⁻¹ (translateLabel t u) = u := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [translateLabel, Function.update_self]
    exact rv_inv_mul_mul_aux' ht (u 0)
  · simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero i)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem translateLabel_inv' {k : ℕ} {t : RV0 O} (ht : t ≠ 0) (u : Fin (k + 1) → RV0 O) :
    translateLabel t (translateLabel t⁻¹ u) = u := by
  have := translateLabel_inv (k := k) (rv0_inv_ne_zero ht) u
  rwa [show t⁻¹⁻¹ = t from inv_inv t] at this

theorem continuous_translateLabel {k : ℕ} {t : RV0 O} (ht : t ≠ 0) :
    Continuous (translateLabel (k := k) t) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [translateLabel, Function.update_self]
    exact (continuous_rv_mul ht).comp (continuous_apply 0)
  · simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero i)]
    exact continuous_apply _

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The normalized chart commutes with the translation. -/
theorem translateLabel_inv_normalizedChart {k : ℕ} {t : RV0 O} (ht : t ≠ 0)
    (u : Fin (k + 1) → RV0 O) (y : Fin (k + 1) → Residue O) :
    translateLabel t⁻¹ (normalizedChart O (translateLabel t u) y) = normalizedChart O u y := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [translateLabel, normalizedChart, Function.update_self]
    exact rv_inv_mul_mul_aux ht (u 0) _
  · simp only [translateLabel, normalizedChart, Function.update_of_ne (Fin.succ_ne_zero i)]

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
theorem translateLabel_div {k : ℕ} {s : RV0 O} (hs : s ≠ 0) (a b : Fin (k + 1) → RV0 O)
    (i : Fin (k + 1)) : translateLabel s a i / translateLabel s b i = a i / b i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [translateLabel, Function.update_self]
    exact rv0_mul_div_mul_left hs _ _
  · simp only [translateLabel, Function.update_of_ne (Fin.succ_ne_zero i)]

/-- Conjugating a map by translations does not change its normalized partial derivatives. -/
theorem hasNormalizedPartials_translate {k : ℕ} {t s : RV0 O} (ht : t ≠ 0) (hs : s ≠ 0)
    {φ : (Fin (k + 1) → RV0 O) → Fin (k + 1) → RV0 O} {u : Fin (k + 1) → RV0 O}
    {D : Matrix (Fin (k + 1)) (Fin (k + 1)) (Residue O)} (h : HasNormalizedPartials O φ u D) :
    HasNormalizedPartials O (fun w => translateLabel s (φ (translateLabel t⁻¹ w)))
      (translateLabel t u) D := by
  intro i j
  have e : (fun r : Residue O => rvResidue O (translateLabel s (φ (translateLabel t⁻¹
      (normalizedChart O (translateLabel t u) (Function.update 1 j r)))) i /
        translateLabel s (φ (translateLabel t⁻¹ (translateLabel t u))) i)) =
      fun r => rvResidue O (φ (normalizedChart O u (Function.update 1 j r)) i / φ u i) := by
    funext r
    rw [translateLabel_inv_normalizedChart ht, translateLabel_inv ht, translateLabel_div hs]
  change HasOrderDerivativeAt _ 1 (D i j)
  rw [e]
  exact h i j

/-- The `Γ`-Jacobian of translated labels. -/
theorem valueJacobian_translate {k : ℕ} {t s : RV0 O} (ht : t ≠ 0) (hs : s ≠ 0)
    {u v : Fin (k + 1) → RV0 O} (hu : u 0 ≠ 0) (hv : v 0 ≠ 0) :
    valueJacobian O (fun i => signedLabel O hO.out (translateLabel t u i))
        (fun i => signedLabel O hO.out (translateLabel s v i)) =
      (signedLabel O hO.out t)⁻¹ * signedLabel O hO.out s *
        valueJacobian O (fun i => signedLabel O hO.out (u i))
          (fun i => signedLabel O hO.out (v i)) := by
  simp only [valueJacobian, Fin.prod_univ_succ, translateLabel, Function.update_self,
    fun i : Fin k => Function.update_of_ne (Fin.succ_ne_zero i) (t * u 0) u,
    fun i : Fin k => Function.update_of_ne (Fin.succ_ne_zero i) (s * v 0) v]
  rw [signedLabel_mul' ht hu, signedLabel_mul' hs hv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end Translate

/-! ### Translating an isomorphism -/

section Canonical

variable {L : Language} [L.Structure K] [L.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := L) O hO.out P)}

local notation "M₀" => canonicalStructure (L := L) O hO.out P

/-- **Translating an isomorphism.** An isomorphism between objects of `μΓRV[k + 1]` with the
constant volume forms `vrv(t)` and `vrv(s)` gives an isomorphism between their translates. -/
theorem MuGammaRVObject.translate_isomorphic {k : ℕ} {U V : MuGammaRVObject M₀ S (k + 1)}
    (F : FormedSet.GammaHom M₀ S U.data V.data) {t s : RV0 O} (ht : t ∈ S.carrier .rv)
    (ht0 : t ≠ 0) (hs : s ∈ S.carrier .rv) (hs0 : s ≠ 0)
    (hUt : ∀ x, U.form x = signedLabel O hO.out t) (hVs : ∀ y, V.form y = signedLabel O hO.out s) :
    (U.translate t ht ht0).Isomorphic (V.translate s hs hs0) := by
  obtain ⟨Fe, hFdef, ⟨B, hB, hBk, hgen⟩, hevery⟩ := F
  refine ⟨⟨Fe, hFdef, ⟨B, hB, hBk, fun x hx => ?_⟩, fun x => ?_⟩⟩
  · obtain ⟨J, ⟨φ, Dm, ⟨U0, V0, hU0, hV0, hu0, hv0, hmaps, hiff⟩, hpart, hdet⟩, hform⟩ :=
      hgen x hx
    have hu0' : U.label x 0 ≠ 0 := U.nonzero x 0
    have hv0' : V.label (Fe x) 0 ≠ 0 := V.nonzero (Fe x) 0
    refine ⟨J, ⟨fun w => translateLabel s (φ (translateLabel t⁻¹ w)), Dm,
      ⟨translateLabel t⁻¹ ⁻¹' U0, translateLabel s⁻¹ ⁻¹' V0,
        hU0.preimage (continuous_translateLabel (rv0_inv_ne_zero ht0)),
        hV0.preimage (continuous_translateLabel (rv0_inv_ne_zero hs0)), ?_, ?_, ?_, ?_⟩,
      hasNormalizedPartials_translate ht0 hs0 hpart, hdet⟩, ?_⟩
    · change translateLabel t⁻¹ (translateLabel t (U.label x)) ∈ U0
      rw [translateLabel_inv ht0]
      exact hu0
    · change translateLabel s⁻¹ (translateLabel s (V.label (Fe x))) ∈ V0
      rw [translateLabel_inv hs0]
      exact hv0
    · intro w hw
      change translateLabel s⁻¹ (translateLabel s (φ (translateLabel t⁻¹ w))) ∈ V0
      rw [translateLabel_inv hs0]
      exact hmaps hw
    · intro w hw z hz
      constructor
      · rintro ⟨y, hy⟩
        have h1 : translateLabel t (U.label y) = w := congrArg Prod.fst hy
        have h2 : translateLabel s (V.label (Fe y)) = z := congrArg Prod.snd hy
        have hC : (translateLabel t⁻¹ w, translateLabel s⁻¹ z) ∈
            U.data.correspondence V.data Fe := ⟨y, by
          rw [← h1, ← h2, translateLabel_inv ht0, translateLabel_inv hs0]
          rfl⟩
        have := (hiff _ hw _ hz).mp hC
        show z = translateLabel s (φ (translateLabel t⁻¹ w))
        rw [← this, translateLabel_inv' hs0]
      · intro hz'
        have hC := (hiff _ hw _ (show translateLabel s⁻¹ z ∈ V0 from hz)).mpr (by
          rw [hz', translateLabel_inv hs0])
        obtain ⟨y, hy⟩ := hC
        refine ⟨y, Prod.ext ?_ ?_⟩
        · have hy1 : U.label y = translateLabel t⁻¹ w := congrArg Prod.fst hy
          change translateLabel t (U.label y) = w
          rw [hy1]
          exact translateLabel_inv' ht0 w
        · have hy2 : V.label (Fe y) = translateLabel s⁻¹ z := congrArg Prod.snd hy
          change translateLabel s (V.label (Fe y)) = z
          rw [hy2]
          exact translateLabel_inv' hs0 z
    · -- the volume forms
      change ((1 : SignedValueGroup O) : WithZero (SignedValueGroup O)) =
        ((1 : SignedValueGroup O) : WithZero (SignedValueGroup O)) * signedValue O hO.out
          (rvJacobian O (translateLabel t (U.label x)) (translateLabel s (V.label (Fe x))) J)
      have hform' : (U.form x : WithZero (SignedValueGroup O)) =
          V.form (Fe x) * signedValue O hO.out (rvJacobian O (U.label x) (V.label (Fe x)) J) :=
        hform
      rw [hUt x, hVs (Fe x), signedValue_rvJacobian] at hform'
      rw [signedValue_rvJacobian, gammaJacobian_eq_valueJacobian
        (show ∀ i, translateLabel t (U.label x) i ≠ 0 from fun i => (U.translate t ht ht0).nonzero x i)
        (show ∀ i, translateLabel s (V.label (Fe x)) i ≠ 0 from
          fun i => (V.translate s hs hs0).nonzero (Fe x) i),
        valueJacobian_translate ht0 hs0 hu0' hv0']
      rw [gammaJacobian_eq_valueJacobian (fun i => U.nonzero x i)
        (fun i => V.nonzero (Fe x) i)] at hform'
      have hJ : signedValue O hO.out (residueRV O J) ≠ 0 := by
        intro h0
        rw [h0, mul_zero, mul_zero] at hform'
        exact WithZero.coe_ne_zero hform'
      obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hJ
      rw [← hg] at hform' ⊢
      simp only [← WithZero.coe_mul, WithZero.coe_inj] at hform' ⊢
      rw [one_mul, hform']
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_one]
      abel
  · -- the total weights
    change (((1 : SignedValueGroup O).2 : O.ValueGroupˣ) : O.ValueGroup) =
      ((1 : SignedValueGroup O).2 : O.ValueGroupˣ) *
        absGammaJacobian O (translateLabel t (U.label x)) (translateLabel s (V.label (Fe x)))
    have h : (((U.form x).2 : O.ValueGroupˣ) : O.ValueGroup) =
        ((V.form (Fe x)).2 : O.ValueGroupˣ) * absGammaJacobian O (U.label x) (V.label (Fe x)) :=
      hevery x
    rw [hUt x, hVs (Fe x), absGammaJacobian_eq_valueJacobian (fun i => U.nonzero x i)
      (fun i => V.nonzero (Fe x) i), ← Units.val_mul] at h
    have h' := Units.val_injective h
    rw [absGammaJacobian_eq_valueJacobian
      (show ∀ i, translateLabel t (U.label x) i ≠ 0 from fun i => (U.translate t ht ht0).nonzero x i)
      (show ∀ i, translateLabel s (V.label (Fe x)) i ≠ 0 from
        fun i => (V.translate s hs hs0).nonzero (Fe x) i),
      valueJacobian_translate ht0 hs0 (U.nonzero x 0) (V.nonzero (Fe x) 0), ← Units.val_mul]
    congr 1
    simp only [Prod.snd_mul, Prod.snd_inv, Prod.snd_one, one_mul]
    rw [h']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel

end Canonical

end IntegrationTCVF.Section3
