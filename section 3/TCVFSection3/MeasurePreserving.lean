module

public import TCVFSection3.VFRegularity

/-!
# Remark 3.5 · Jacobians of identities, composites and inverses

At regular points (`EssentialBijection.IsRegularAt`) the `VF`-Jacobians of Definition 3.4 behave as
expected:

* the identity has Jacobian `1` (`EssentialBijection.hasVFJacobian_refl`);
* `F ≫ G` has Jacobian `J_G · J_F` (`EssentialBijection.hasVFJacobian_comp`): the partial derivatives
  of the composite are the product of the matrices, by the chain rule along the coordinate lines
  (`HasStrictPartialsAt.hasOrderDerivativeAt_curve`);
* `F⁻¹` has Jacobian `J⁻¹`, and `J ≠ 0` (`EssentialBijection.hasVFJacobian_symm`): composing the
  coordinate lines with `F⁻¹ ∘ F = id` gives `D_{F⁻¹} D_F = 1`.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
  GeneralizedEuler.Section5 FirstOrder Set Filter Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

attribute [local instance] Preorder.topology

local instance mpOrderTopology : OrderTopology K := ⟨rfl⟩

/-! ### Partial derivatives that agree near a point -/

omit hO in
/-- Two maps that agree on an open set around `a` have the same partial derivatives at `a`. -/
theorem hasOrderDerivativeAt_partial_congr {n m : ℕ} {f g : (Fin n → K) → Fin m → K}
    {U : Set (Fin n → K)} (hU : IsOpen U) {a : Fin n → K} (ha : a ∈ U) (hfg : EqOn f g U)
    {i : Fin m} {j : Fin n} {d : K}
    (hd : HasOrderDerivativeAt (fun r => f (Function.update a j r) i) (a j) d) :
    HasOrderDerivativeAt (fun r => g (Function.update a j r) i) (a j) d := by
  have hcont : Continuous fun r : K => Function.update a j r :=
    continuous_const.update j continuous_id
  have hpre : (fun r : K => Function.update a j r) ⁻¹' U ∈ 𝓝 (a j) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds ha)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpre
  refine derivative_of_agreement_near hd (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)) fun h hh => ?_
  have hmem : a j + h ∈ Ioo l u := by
    have h1 := lt_of_lt_of_le hh (min_le_left _ _)
    have h2 := lt_of_lt_of_le hh (min_le_right _ _)
    rw [abs_lt] at h1 h2
    constructor <;> linarith [h1.1, h2.2]
  exact congrFun (hfg (hsub hmem)) i

/-! ### Jacobians at regular points -/

section General

variable {L : Language} {E : Type*} {M : SortedStructure L E (CanonicalSort O)}
  {S : SortedSubstructure M} {k r r' r'' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
  {C : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r'')))}

omit [IsStrictOrderedRing K] hO in
/-- The `VF`-part of `H` agrees with any `VF`-part supplied by a Jacobian. -/
theorem EssentialBijection.vfPart_eqOn (H : EssentialBijection (M := M) (S := S) k A B)
    {x : H.domain} {U : Set (Fin k → K)} {g : (Fin k → K) → Fin k → K}
    (hU : ∀ a ∈ U, ∃ h : mixedPoint a (x.val .rv) ∈ H.domain,
      (H.equiv ⟨_, h⟩).val .rv = (H.equiv x).val .rv ∧ (H.equiv ⟨_, h⟩).val .vf = g a) :
    EqOn (H.vfPart (x.val .rv)) g U := fun a ha => by
  obtain ⟨h, -, hv⟩ := hU a ha
  rw [H.vfPart_of_mem h, hv]

omit hO in
/-- A Jacobian at a regular point is the determinant of the strict partial derivatives. -/
theorem EssentialBijection.det_eq_of_regular (H : EssentialBijection (M := M) (S := S) k A B)
    {x : H.domain} {J : K} (hJ : H.HasVFJacobian x J) {D : Matrix (Fin k) (Fin k) K}
    (hD : HasStrictPartialsAt (H.vfPart (x.val .rv)) (x.val .vf) D) : D.det = J := by
  obtain ⟨U, g, hU, hxU, hval, D', hD', hdet⟩ := hJ
  rw [← hdet]
  congr 1
  ext i j
  have h1 := hD.hasOrderDerivativeAt_partial j i
  exact h1.unique (hasOrderDerivativeAt_partial_congr hU hxU (H.vfPart_eqOn hval).symm (hD' i j))

omit hO in
/-- **The identity has Jacobian `1`** at its regular points. -/
theorem EssentialBijection.hasVFJacobian_refl (hA : SortedDefinableOver M S.carrier A)
    (x : (EssentialBijection.refl (k := k) hA).domain)
    (hx : (EssentialBijection.refl (k := k) hA).IsRegularAt x) :
    (EssentialBijection.refl (k := k) hA).HasVFJacobian x 1 := by
  classical
  obtain ⟨⟨U, hU, hxU, hval⟩, -⟩ := hx
  refine ⟨U, id, hU, hxU, fun a ha => ?_, 1, fun i j => ?_, Matrix.det_one⟩
  · obtain ⟨h, -⟩ := hval a ha
    exact ⟨h, rfl, rfl⟩
  · by_cases hij : i = j
    · subst hij
      simpa [Matrix.one_apply] using hasOrderDerivativeAt_id (x.val .vf i)
    · simpa [Matrix.one_apply, hij, Function.update_of_ne hij] using
        hasOrderDerivativeAt_const (x.val .vf i) (x.val .vf j)

omit [IsStrictOrderedRing K] hO in
theorem EssentialBijection.vfPart_self (H : EssentialBijection (M := M) (S := S) k A B)
    (x : H.domain) : H.vfPart (x.val .rv) (x.val .vf) = (H.equiv x).val .vf := by
  have hx : mixedPoint (x.val .vf) (x.val .rv) = x.val := mixedPoint_eta _
  have hmem : mixedPoint (x.val .vf) (x.val .rv) ∈ H.domain := hx ▸ x.2
  rw [H.vfPart_of_mem hmem, show (⟨_, hmem⟩ : H.domain) = x from Subtype.ext hx]

omit hO in
/-- **The Jacobian of a composite** at a point where both maps are regular is the product of the
Jacobians. -/
theorem EssentialBijection.hasVFJacobian_comp (F : EssentialBijection (M := M) (S := S) k A B)
    (G : EssentialBijection (M := M) (S := S) k B C) (hd hr)
    (x : (F.compOfSmall G hd hr).domain) {JF JG : K}
    (hF : F.HasVFJacobian ⟨x.1, x.2.1⟩ JF)
    (hG : G.HasVFJacobian ⟨(F.equiv ⟨x.1, x.2.1⟩).1, x.2.2⟩ JG)
    (rF : F.IsRegularAt ⟨x.1, x.2.1⟩) (rG : G.IsRegularAt ⟨(F.equiv ⟨x.1, x.2.1⟩).1, x.2.2⟩) :
    (F.compOfSmall G hd hr).HasVFJacobian x (JG * JF) := by
  classical
  obtain ⟨-, D, hD⟩ := rF
  obtain ⟨-, D', hD'⟩ := rG
  have hdetD := F.det_eq_of_regular hF hD
  have hdetD' := G.det_eq_of_regular hG hD'
  obtain ⟨U, g, hU, hxU, hval, -⟩ := hF
  obtain ⟨U', g', hU', hyU', hval', -⟩ := hG
  set x₁ : F.domain := ⟨x.1, x.2.1⟩ with hx₁
  set y : G.domain := ⟨(F.equiv x₁).1, x.2.2⟩ with hy
  have hFa : F.vfPart (x.1 .rv) (x.1 .vf) = y.val .vf := F.vfPart_self x₁
  -- a neighbourhood of `x` on which `F` lands where `G` is given by `g'`
  have hN : U ∩ F.vfPart (x.1 .rv) ⁻¹' U' ∈ 𝓝 (x.1 .vf) :=
    inter_mem (hU.mem_nhds hxU) (hD.continuousAt.preimage_mem_nhds
      (hU'.mem_nhds (by rw [hFa]; exact hyU')))
  obtain ⟨W, hWsub, hWo, haW⟩ := mem_nhds_iff.mp hN
  refine ⟨W, fun a => g' (F.vfPart (x.1 .rv) a), hWo, haW, fun a ha => ?_, D' * D,
    fun i j => ?_, by rw [Matrix.det_mul, hdetD', hdetD]⟩
  · obtain ⟨h1, hrv1, -⟩ := hval a (hWsub ha).1
    obtain ⟨h2, hrv2, hvf2⟩ := hval' _ (hWsub ha).2
    have hFv : (F.equiv ⟨_, h1⟩).val = mixedPoint (F.vfPart (x.1 .rv) a) (y.val .rv) := by
      rw [← mixedPoint_eta (F.equiv ⟨_, h1⟩).val, hrv1, F.vfPart_of_mem h1]
    have h2' : (F.equiv ⟨_, h1⟩).val ∈ G.domain := by rw [hFv]; exact h2
    have e : (⟨(F.equiv ⟨_, h1⟩).val, h2'⟩ : G.domain) = ⟨_, h2⟩ := Subtype.ext hFv
    refine ⟨⟨h1, h2'⟩, ?_, ?_⟩
    · change (G.equiv ⟨(F.equiv ⟨_, h1⟩).val, h2'⟩).val .rv = (G.equiv y).val .rv
      rw [e]
      exact hrv2
    · change (G.equiv ⟨(F.equiv ⟨_, h1⟩).val, h2'⟩).val .vf = g' (F.vfPart (x.1 .rv) a)
      rw [e]
      exact hvf2
  · obtain ⟨η, hη, hbox⟩ := exists_box_subset (hU'.mem_nhds hyU')
    have hg' : HasStrictPartialsAt g' (y.val .vf) D' :=
      hD'.congr_nhds hη fun z hz => G.vfPart_eqOn hval' (hbox z hz)
    have h := hg'.hasOrderDerivativeAt_curve (γ := fun r => F.vfPart (x.1 .rv)
      (Function.update (x.1 .vf) j r)) (a := x.1 .vf j) (by rw [Function.update_eq_self]; exact hFa)
      (γ' := fun l => D l j) (fun l => hD.hasOrderDerivativeAt_partial j l) i
    simpa [Matrix.mul_apply] using h

omit hO in
/-- **The Jacobian of an inverse** at a point where the inverse is regular is the inverse of the
Jacobian, which is nonzero. -/
theorem EssentialBijection.hasVFJacobian_symm (F : EssentialBijection (M := M) (S := S) k A B)
    (x : F.domain) {J : K} (hF : F.HasVFJacobian x J)
    (rS : F.symm.IsRegularAt ⟨(F.equiv x).val, (F.equiv x).2⟩) :
    F.symm.HasVFJacobian ⟨(F.equiv x).val, (F.equiv x).2⟩ J⁻¹ ∧ J ≠ 0 := by
  classical
  obtain ⟨⟨V, hV, hyV, hvalV⟩, E, hE⟩ := rS
  obtain ⟨U, g, hU, hxU, hval, DF, hDF, hdetF⟩ := hF
  set t' := (F.equiv x).val .rv with ht'
  -- `F⁻¹ ∘ g` is the identity on `U`
  have hkey (a : Fin k → K) (ha : a ∈ U) : F.symm.vfPart t' (g a) = a := by
    obtain ⟨h1, hrv1, hvf1⟩ := hval a ha
    have hFv : (F.equiv ⟨_, h1⟩).val = mixedPoint (g a) t' := by
      rw [← mixedPoint_eta (F.equiv ⟨_, h1⟩).val, hrv1, hvf1]
    have hmem : mixedPoint (g a) t' ∈ F.symm.domain := by
      rw [← hFv]
      exact (F.equiv ⟨_, h1⟩).2
    rw [F.symm.vfPart_of_mem hmem]
    have e : (⟨mixedPoint (g a) t', hmem⟩ : F.range) = F.equiv ⟨_, h1⟩ := Subtype.ext hFv.symm
    change (F.equiv.symm ⟨mixedPoint (g a) t', hmem⟩).val .vf = a
    rw [e, Equiv.symm_apply_apply]
    rfl
  have hga : g (x.val .vf) = (F.equiv x).val .vf := by
    obtain ⟨h1, -, hvf1⟩ := hval _ hxU
    rw [← hvf1, show (⟨_, h1⟩ : F.domain) = x from Subtype.ext (mixedPoint_eta _)]
  have hED : E * DF = 1 := by
    ext l j
    have h1 := hE.hasOrderDerivativeAt_curve (γ := fun r => g (Function.update (x.val .vf) j r))
      (a := x.val .vf j) (by rw [Function.update_eq_self]; exact hga) (γ' := fun m => DF m j)
      (fun m => hDF m j) l
    have hid : HasOrderDerivativeAt (fun r => (id (Function.update (x.val .vf) j r) : Fin k → K) l)
        (x.val .vf j) ((1 : Matrix (Fin k) (Fin k) K) l j) := by
      by_cases hlj : l = j
      · subst hlj
        simpa [Matrix.one_apply] using hasOrderDerivativeAt_id (x.val .vf l)
      · simpa [Matrix.one_apply, hlj, Function.update_of_ne hlj] using
          hasOrderDerivativeAt_const (x.val .vf l) (x.val .vf j)
    have h2 := hasOrderDerivativeAt_partial_congr hU hxU
      (g := fun a => F.symm.vfPart t' (g a)) (fun a ha => (hkey a ha).symm) hid
    rw [Matrix.mul_apply]
    exact h1.unique h2
  have hdetE : E.det * J = 1 := by rw [← hdetF, ← Matrix.det_mul, hED, Matrix.det_one]
  have hJ : J ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hdetE
    exact zero_ne_one hdetE
  refine ⟨⟨V, F.symm.vfPart t', hV, hyV, fun b hb => ?_, E,
    fun i j => hE.hasOrderDerivativeAt_partial j i, eq_inv_of_mul_eq_one_left hdetE⟩, hJ⟩
  obtain ⟨h, hrv⟩ := hvalV b hb
  exact ⟨h, hrv, (F.symm.vfPart_of_mem h).symm⟩

/-- **`F` preserves the volume forms `ω`, `σ`**, with the Jacobian read through `χ` (`rv` for
`μVF`, the signed valuation for `μΓVF`): `ω(x) = σ(F x) · χ(jcb F(x))` outside a definable set of
`VF`-dimension less than `k`. -/
@[expose]
def EssentialBijection.Preserves {W : Type*} [CommGroupWithZero W] (χ : K → W)
    (F : EssentialBijection (M := M) (S := S) k A B) (ω : A → W) (σ : B → W) : Prop :=
  ∃ N : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r))),
    SortedDefinableOver M S.carrier N ∧ VFDimLT N k ∧
    ∀ x : F.domain, x.val ∉ N → ∃ J : K, F.HasVFJacobian x J ∧
      ω ⟨x.val, F.domain_subset x.property⟩ =
        σ ⟨(F.equiv x).val, F.range_subset (F.equiv x).property⟩ * χ J

end General

/-! ### Preservation of volume forms by identities, composites and inverses -/

section Canonical

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {k r r' r'' : ℕ}
  {A : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r)))}
  {B : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r')))}
  {C : Set (SortedAssignment (CanonicalSort O) (MixedVariables k (Fin r'')))}
  {W : Type*} [CommGroupWithZero W] (χ : K → W)

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The identity preserves every volume form. -/
theorem EssentialBijection.Preserves.refl (hχ : χ 1 = 1) (reg : VFRegularity S)
    (hA : SortedDefinableOver M₀ S.carrier A) (ω : A → W) :
    (EssentialBijection.refl (k := k) hA).Preserves χ ω ω := by
  obtain ⟨N, hN, hNk, hreg⟩ := reg (EssentialBijection.refl (k := k) hA)
  exact ⟨N, hN, hNk, fun x hx => ⟨1, EssentialBijection.hasVFJacobian_refl hA x (hreg x hx),
    by rw [hχ, mul_one]; rfl⟩⟩

/-- A composite of form-preserving essential bijections preserves the forms. -/
theorem EssentialBijection.Preserves.comp (hχ : ∀ a b, χ (a * b) = χ a * χ b)
    (I : VFDimensionInputs S) (reg : VFRegularity S)
    (hA : SortedDefinableOver M₀ S.carrier A) (hB : SortedDefinableOver M₀ S.carrier B)
    (hC : SortedDefinableOver M₀ S.carrier C) {F : EssentialBijection (M := M₀) (S := S) k A B}
    {G : EssentialBijection (M := M₀) (S := S) k B C} {ω : A → W} {σ : B → W} {τ : C → W}
    (hF : F.Preserves χ ω σ) (hG : G.Preserves χ σ τ) :
    (F.comp I hA hB hC G).Preserves χ ω τ := by
  obtain ⟨NF, hNF, hNFk, hFp⟩ := hF
  obtain ⟨NG, hNG, hNGk, hGp⟩ := hG
  obtain ⟨RF, hRF, hRFk, hFr⟩ := reg F
  obtain ⟨RG, hRG, hRGk, hGr⟩ := reg G
  obtain ⟨hPG, hPGk⟩ := F.vfDimLT_preimage I hNG hNGk
  obtain ⟨hPR, hPRk⟩ := F.vfDimLT_preimage I hRG hRGk
  refine ⟨(NF ∪ RF) ∪ ({x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ NG} ∪
      {x | ∃ h : x ∈ F.domain, (F.equiv ⟨x, h⟩).val ∈ RG}),
    (hNF.union hRF).union (hPG.union hPR),
    I.union (hNF.union hRF) (hPG.union hPR) (I.union hNF hRF hNFk hRFk)
      (I.union hPG hPR hPGk hPRk), fun x hx => ?_⟩
  have hx1 : x.1 ∉ NF := fun h => hx (Or.inl (Or.inl h))
  have hx2 : x.1 ∉ RF := fun h => hx (Or.inl (Or.inr h))
  have hy1 : (F.equiv ⟨x.1, x.2.1⟩).val ∉ NG := fun h => hx (Or.inr (Or.inl ⟨x.2.1, h⟩))
  have hy2 : (F.equiv ⟨x.1, x.2.1⟩).val ∉ RG := fun h => hx (Or.inr (Or.inr ⟨x.2.1, h⟩))
  obtain ⟨JF, hJF, hωF⟩ := hFp ⟨x.1, x.2.1⟩ hx1
  obtain ⟨JG, hJG, hωG⟩ := hGp ⟨_, x.2.2⟩ hy1
  refine ⟨JG * JF, F.hasVFJacobian_comp G _ _ x hJF hJG (hFr _ hx2) (hGr ⟨_, x.2.2⟩ hy2), ?_⟩
  rw [hχ, ← mul_assoc]
  exact hωF.trans (congrArg (· * χ JF) hωG)

/-- The inverse of a form-preserving essential bijection preserves the forms. -/
theorem EssentialBijection.Preserves.symm (hχinv : ∀ a, χ a⁻¹ = (χ a)⁻¹)
    (hχne : ∀ a, a ≠ 0 → χ a ≠ 0) (I : VFDimensionInputs S) (reg : VFRegularity S)
    {F : EssentialBijection (M := M₀) (S := S) k A B} {ω : A → W} {σ : B → W}
    (hF : F.Preserves χ ω σ) : F.symm.Preserves χ σ ω := by
  obtain ⟨NF, hNF, hNFk, hFp⟩ := hF
  obtain ⟨RS, hRS, hRSk, hSr⟩ := reg F.symm
  obtain ⟨hPN, hPNk⟩ := F.symm.vfDimLT_preimage I hNF hNFk
  refine ⟨{y | ∃ h : y ∈ F.symm.domain, (F.symm.equiv ⟨y, h⟩).val ∈ NF} ∪ RS, hPN.union hRS,
    I.union hPN hRS hPNk hRSk, fun y hy => ?_⟩
  set x : F.domain := F.equiv.symm y with hxdef
  have hyx : F.equiv x = y := F.equiv.apply_symm_apply y
  obtain ⟨Jc, hJ, hω⟩ := hFp x fun h => hy (Or.inl ⟨y.2, h⟩)
  have hreg : F.symm.IsRegularAt ⟨(F.equiv x).val, (F.equiv x).2⟩ := by
    have e : (⟨(F.equiv x).val, (F.equiv x).2⟩ : F.symm.domain) = y := by
      rw [hyx]
    rw [e]
    exact hSr y fun h => hy (Or.inr h)
  obtain ⟨hJs, hJ0⟩ := F.hasVFJacobian_symm x hJ hreg
  have hχ : χ Jc ≠ 0 := hχne Jc hJ0
  refine ⟨Jc⁻¹, ?_, ?_⟩
  · have e : (⟨(F.equiv x).val, (F.equiv x).2⟩ : F.symm.domain) = y := by rw [hyx]
    rw [← e]
    exact hJs
  · rw [hχinv]
    change σ ⟨y.val, _⟩ = ω ⟨x.val, F.domain_subset x.property⟩ * (χ Jc)⁻¹
    rw [hω, mul_assoc, mul_inv_cancel₀ hχ, mul_one]
    congr 1
    exact Subtype.ext (congrArg Subtype.val hyx).symm

end Canonical

end IntegrationTCVF.Section3
