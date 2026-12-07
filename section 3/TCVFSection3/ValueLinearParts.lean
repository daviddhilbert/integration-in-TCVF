module

public import TCVFSection3.SignAdaptedPartitions
import all Section4.SignedValueGeneration

/-!
# Remark 3.5 for `μΓ[k]` · Linear parts of identities, composites and inverses

A morphism of `μΓ[k]` (Definition 3.14) is a bijection `F` of tagged families with two
properties: the identity of total weights in `|Γ|` at every point, and the signed identity
`ω = σ ∘ F · jcb_Γ F · sgn det D` off a small definable set, where `D` is the linear part of `F`
(`HasLinearPartAt`). Every field but the bijection is a proposition, so two morphisms are equal
when their bijections are (`ValueFormedSet.Hom.ext_toEquiv`).

This file gives the pointwise facts behind the identities, composites and inverses of morphisms:

* the `Γ`-Jacobian is a cocycle (`valueJacobian_mul_valueJacobian`, `valueJacobian_swap`), so the
  identity of total weights composes and inverts (`everywhere_trans`, `everywhere_symm`);
* the identity has linear part `1` everywhere (`hasLinearPartAt_id`);
* **chain rule**: if `F` has linear part `D` at `p` and `G` has linear part `E` at `F p`, then
  `G ∘ F` has linear part `E D` at `p` (`HasLinearPartAt.comp`); affine maps with fixed signs are
  continuous for the topology of `Γ` (`continuous_signedAffine`);
* **inverse rule**: if `F` has linear part `D` at `p`, `det D ≠ 0` and `p` is an interior point of
  its piece, then `F⁻¹` has linear part `D⁻¹` at `F p` (`HasLinearPartAt.symm`);
* the signs of the determinants multiply and invert (`sign_det_mul`, `sign_det_inv`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section4.Polyhedral
open FirstOrder Set Topology

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  {𝕂 : Type*} [Field 𝕂] [Module 𝕂 (Additive O.ValueGroupˣ)]

/-! ### Morphisms are determined by their bijections -/

/-- Two morphisms of `μΓ[k]` with the same bijection are equal: the other fields are
propositions. -/
theorem ValueFormedSet.Hom.ext_toEquiv [LinearOrder 𝕂] {k : ℕ} {U V : ValueFormedSet (O := O) k}
    {F G : ValueFormedSet.Hom (J := J) A 𝕂 U V} (h : F.toEquiv = G.toEquiv) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-! ### The `Γ`-Jacobian is a cocycle -/

/-- `jcb_Γ(α, β) · jcb_Γ(β, γ) = jcb_Γ(α, γ)`. -/
theorem valueJacobian_mul_valueJacobian {k : ℕ} (α β γ : Fin k → SignedValueGroup O) :
    valueJacobian O α β * valueJacobian O β γ = valueJacobian O α γ := by
  simp only [valueJacobian]
  group

/-- `jcb_Γ(β, α) = jcb_Γ(α, β)⁻¹`. -/
theorem valueJacobian_swap {k : ℕ} (α β : Fin k → SignedValueGroup O) :
    valueJacobian O β α = (valueJacobian O α β)⁻¹ := by
  simp only [valueJacobian]
  group

/-- `jcb_Γ(α, α) = 1`. -/
theorem valueJacobian_self {k : ℕ} (α : Fin k → SignedValueGroup O) :
    valueJacobian O α α = 1 := by
  simp only [valueJacobian]
  group

/-- The identity of total weights in `|Γ|` composes. -/
theorem everywhere_trans {k : ℕ} {U V W : ValueFormedSet (O := O) k}
    (F : U.points ≃ V.points) (G : V.points ≃ W.points)
    (hF : ∀ p : U.points,
      (U.formAt p).2 = (V.formAt (F p)).2 * (valueJacobian O p.2.val (F p).2.val).2)
    (hG : ∀ p : V.points,
      (V.formAt p).2 = (W.formAt (G p)).2 * (valueJacobian O p.2.val (G p).2.val).2)
    (p : U.points) :
    (U.formAt p).2 = (W.formAt ((F.trans G) p)).2 *
      (valueJacobian O p.2.val ((F.trans G) p).2.val).2 := by
  rw [hF p, hG (F p), Equiv.trans_apply, mul_assoc, ← Prod.snd_mul,
    mul_comm (valueJacobian O _ _), valueJacobian_mul_valueJacobian]

/-- The identity of total weights in `|Γ|` inverts. -/
theorem everywhere_symm {k : ℕ} {U V : ValueFormedSet (O := O) k}
    (F : U.points ≃ V.points)
    (hF : ∀ p : U.points,
      (U.formAt p).2 = (V.formAt (F p)).2 * (valueJacobian O p.2.val (F p).2.val).2)
    (q : V.points) :
    (V.formAt q).2 = (U.formAt (F.symm q)).2 *
      (valueJacobian O q.2.val (F.symm q).2.val).2 := by
  have h := hF (F.symm q)
  rw [Equiv.apply_symm_apply] at h
  rw [h, valueJacobian_swap, Prod.snd_inv]
  group

/-! ### Signs of determinants -/

/-- Signs of determinants multiply. -/
theorem sign_det_mul [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {k : ℕ}
    {D E : Matrix (Fin k) (Fin k) 𝕂} {s t : SignTypeˣ}
    (hs : (s : SignType) = SignType.sign D.det) (ht : (t : SignType) = SignType.sign E.det) :
    ((t * s : SignTypeˣ) : SignType) = SignType.sign (E * D).det := by
  rw [Matrix.det_mul, sign_mul, ← hs, ← ht, Units.val_mul]

/-- The inverse of a matrix with nonzero determinant has a determinant of the same sign. -/
theorem sign_det_inv [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {k : ℕ}
    {D : Matrix (Fin k) (Fin k) 𝕂} (hdet : D.det ≠ 0) :
    SignType.sign D⁻¹.det = SignType.sign D.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rcases lt_or_gt_of_ne hdet with h | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.mpr h)]
  · rw [sign_pos h, sign_pos (inv_pos.mpr h)]

/-- The sign of a nonzero element is a unit of `SignType`. -/
theorem sign_ne_zero_of_ne [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] {d : 𝕂} (hd : d ≠ 0) :
    SignType.sign d ≠ 0 :=
  sign_ne_zero.mpr hd

/-! ### Linear parts -/

section LinearParts

variable [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] in
/-- **The identity has linear part `1`** at every point. -/
theorem hasLinearPartAt_id {k : ℕ} {U : ValueFormedSet (O := O) k} (p : U.points) :
    HasLinearPartAt 𝕂 (id : U.points → U.points) p 1 := by
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  refine ⟨univ, isOpen_univ, mem_univ _, 0, fun q hq hs _ => ⟨hq, hs, fun i => ?_⟩⟩
  simp [Matrix.one_apply]

variable [IsStrictOrderedModule 𝕂 (Additive O.ValueGroupˣ)]

/-- The affine map with prescribed signs `γ ↦ (b, Dγ + δ)` is continuous for the topology of
`Γ`. -/
theorem continuous_signedAffine {k : ℕ} (b : Fin k → SignTypeˣ)
    (D : Matrix (Fin k) (Fin k) 𝕂) (δ : Fin k → Additive O.ValueGroupˣ) :
    @Continuous _ _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O)
      (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O)
      (fun x : Fin k → SignedValueGroup O => fun i =>
        ((b i, Additive.toMul (∑ j, D i j • Additive.ofMul (x j).2 + δ i)) :
          SignedValueGroup O)) := by
  let _ : TopologicalSpace (Additive O.ValueGroupˣ) := Preorder.topology _
  have _ : OrderTopology (Additive O.ValueGroupˣ) := ⟨rfl⟩
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  have h1 := continuous_values (O := O) (k := k)
  have h2 : Continuous (fun z : Fin k → Additive O.ValueGroupˣ =>
      fun i => ∑ j, D i j • z j + δ i) :=
    continuous_pi fun i => (continuous_finsetSum _ fun j _ =>
      (continuous_const_smul_order (F := 𝕂) (D i j)).comp (continuous_apply j)).add continuous_const
  have h3 := continuous_signInsert (O := O) b
  exact h3.comp (h2.comp h1)

/-- **Chain rule for linear parts**: if `F` has linear part `D` at `p` and `G` has linear part
`E` at `F p`, then `G ∘ F` has linear part `E D` at `p`. -/
theorem HasLinearPartAt.comp {k : ℕ} {U V W : ValueFormedSet (O := O) k}
    {F : U.points → V.points} {G : V.points → W.points} {p : U.points}
    {D E : Matrix (Fin k) (Fin k) 𝕂} (hF : HasLinearPartAt 𝕂 F p D)
    (hG : HasLinearPartAt 𝕂 G (F p) E) : HasLinearPartAt 𝕂 (G ∘ F) p (E * D) := by
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  obtain ⟨N1, hN1, hp1, δ1, h1⟩ := hF
  obtain ⟨N2, hN2, hp2, δ2, h2⟩ := hG
  let Φ := fun x : Fin k → SignedValueGroup O => fun i =>
    ((((F p).2.val i).1, Additive.toMul (∑ j, D i j • Additive.ofMul (x j).2 + δ1 i)) :
      SignedValueGroup O)
  have hΦ : ∀ q : U.points, q.1 = p.1 → (∀ i, (q.2.val i).1 = (p.2.val i).1) → q.2.val ∈ N1 →
      (F q).2.val = Φ q.2.val := by
    intro q hq hs hN
    obtain ⟨-, hsg, hval⟩ := h1 q hq hs hN
    funext i
    exact Prod.ext (hsg i) (congrArg Additive.toMul (hval i))
  refine ⟨N1 ∩ Φ ⁻¹' N2, hN1.inter (hN2.preimage (continuous_signedAffine _ D δ1)),
    ⟨hp1, ?_⟩, fun i => ∑ j, E i j • δ1 j + δ2 i, fun q hq hs hN => ?_⟩
  · change Φ p.2.val ∈ N2
    rw [← hΦ p rfl (fun _ => rfl) hp1]
    exact hp2
  · obtain ⟨ht1, hsg1, hval1⟩ := h1 q hq hs hN.1
    have hFq : (F q).2.val ∈ N2 := by rw [hΦ q hq hs hN.1]; exact hN.2
    obtain ⟨ht2, hsg2, hval2⟩ := h2 (F q) ht1 hsg1 hFq
    refine ⟨ht2, hsg2, fun i => ?_⟩
    change Additive.ofMul ((G (F q)).2.val i).2 = _
    rw [hval2 i]
    simp only [hval1, Finset.smul_sum, smul_add, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    abel

/-- **Inverse rule for linear parts**: if `F` has linear part `D` at a point `p` interior to its
piece and `det D ≠ 0`, then `F⁻¹` has linear part `D⁻¹` at `F p`. -/
theorem HasLinearPartAt.symm {k : ℕ} {U V : ValueFormedSet (O := O) k}
    {F : U.points ≃ V.points} {p : U.points} {D : Matrix (Fin k) (Fin k) 𝕂}
    (hdet : D.det ≠ 0) (hF : HasLinearPartAt 𝕂 F p D)
    (hint : p.2.val ∈ @interior _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O)
      (U.piece p.1)) :
    HasLinearPartAt 𝕂 F.symm (F p) D⁻¹ := by
  classical
  let _ : TopologicalSpace (SignedValueGroup O) := gammaTopology O
  obtain ⟨N1, hN1, hp1, δ, h1⟩ := hF
  have hDu : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hDu)
  have hDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hDu)
  let δ' : Fin k → Additive O.ValueGroupˣ := -actRows D⁻¹ δ
  let Ψ := fun y : Fin k → SignedValueGroup O => fun i =>
    ((((p.2.val i).1, Additive.toMul (∑ j, D⁻¹ i j • Additive.ofMul (y j).2 + δ' i))) :
      SignedValueGroup O)
  have hval : ∀ q : U.points, q.1 = p.1 → (∀ i, (q.2.val i).1 = (p.2.val i).1) → q.2.val ∈ N1 →
      (fun i => Additive.ofMul ((F q).2.val i).2) =
        actRows D (fun j => Additive.ofMul (q.2.val j).2) + δ := by
    intro q hq hs hN
    funext i
    exact (h1 q hq hs hN).2.2 i
  have hΨ : ∀ y : Fin k → SignedValueGroup O,
      (fun i => Additive.ofMul (Ψ y i).2) =
        actRows D⁻¹ (fun j => Additive.ofMul (y j).2) + δ' := by
    intro y; funext i; rfl
  have hback : ∀ (x y : Fin k → Additive O.ValueGroupˣ), y = actRows D x + δ →
      x = actRows D⁻¹ y + δ' := by
    intro x y hy
    rw [hy, actRows_add, ← actRows_mul, hinvD, actRows_one]
    simp [δ']
  have hfwd : ∀ (x y : Fin k → Additive O.ValueGroupˣ), x = actRows D⁻¹ y + δ' →
      actRows D x + δ = y := by
    intro x y hx
    rw [hx, actRows_add, ← actRows_mul, hDinv, actRows_one]
    simp only [δ']
    have : actRows D (-actRows D⁻¹ δ) = -δ := by
      have h0 := actRows_add D (-actRows D⁻¹ δ) (actRows D⁻¹ δ)
      rw [neg_add_cancel, ← actRows_mul, hDinv, actRows_one] at h0
      funext r
      have := congrFun h0 r
      simp only [actRows, Pi.zero_apply, smul_zero, Finset.sum_const_zero, Pi.add_apply] at this ⊢
      exact (neg_eq_of_add_eq_zero_left this.symm).symm
    rw [this]
    abel
  have hΨp : Ψ (F p).2.val = p.2.val := by
    funext i
    refine Prod.ext rfl ?_
    have := congrFun (hback _ _ (hval p rfl (fun _ => rfl) hp1)) i
    exact (congrArg Additive.toMul ((congrFun (hΨ (F p).2.val) i).trans this.symm))
  refine ⟨Ψ ⁻¹' (N1 ∩ interior (U.piece p.1)),
    (hN1.inter isOpen_interior).preimage (continuous_signedAffine _ D⁻¹ δ'),
    by rw [mem_preimage, hΨp]; exact ⟨hp1, hint⟩, δ', fun r hr hs hrN => ?_⟩
  let q : U.points := ⟨p.1, Ψ r.2.val, interior_subset hrN.2⟩
  have hqF := h1 q rfl (fun _ => rfl) hrN.1
  have hFq : F q = r := by
    refine Sigma.subtype_ext (hqF.1.trans hr.symm) ?_
    funext i
    refine Prod.ext ((hqF.2.1 i).trans (hs i).symm) ?_
    have := congrFun (hfwd _ _ (hΨ r.2.val)) i
    have h2 := congrFun (hval q rfl (fun _ => rfl) hrN.1) i
    exact congrArg Additive.toMul (h2.trans this)
  have hq : F.symm r = q := by rw [← hFq, Equiv.symm_apply_apply]
  rw [hq, Equiv.symm_apply_apply]
  exact ⟨rfl, fun _ => rfl, fun i => rfl⟩

end LinearParts

end IntegrationTCVF.Section3
