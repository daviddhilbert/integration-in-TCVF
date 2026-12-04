module

public import TCVFSection3.GammaToRV
public import TCVFSection3.Lemma317
public import TCVFSection3.Remark324
import all Section4.ResidueGrading

/-!
# Proposition 3.19 · a piece of Lemma 3.17 is a product `U' × I^♯`

Let `V ⊆ RV^n` carry a definable volume form `ω`. Lemma 3.17, applied to the graph of `ω`
(`formGraph`), gives pieces `ρ : V' → V` on which `ρ` is the monomial map
`t ↦ (c_i Π_j P(M_ij)(t_j))_i` (`MonomialOn`), with `⋃_{t ∈ V'} t × ω(ρ(t))^♯ = U' × I^♯`. So a
point `t` of `V'` is a point `u` of `U' ⊆ (K^+)^{k'}` followed by a point `z` of `RV^{n - k'}`, the
value `ω(ρ(t))` depends only on `vrv(z)`, and so does `vrv(ρ(t))`, since the coordinates of `u` are
residues. Let `I ⊆ Γ^{n - k'}` be the set of these values `vrv(z)`. The map `(u, z) ↦ ρ(u, z)` is
an isomorphism of `μΓRV[n]` from `(U', 1) × (I^♯, σ ∘ vrv)` onto `(ρ(V'), ω)`: its normalized
Jacobian is the constant matrix `M` of exponents, and the volume form
`σ(vrv(z)) = ω(ρ(t)) · jcb_Γ ρ(t) · sgn det M` is what the definition of an isomorphism asks for.
The sign `sgn det M` is put into `σ`. The definability of `I` and `σ` in `Γ` is reflected from the
definability of their pullbacks (`reflect`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section3 GeneralizedEuler.Section4
open GeneralizedEuler.Section5 GeneralizedEuler.Section4.Polyhedral ValueObject FirstOrder Set

set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  [hO : Fact (IsOrderConvex O)]

/-! ### Products of coordinates -/

section Products

variable {J : Language} [J.Structure K] [J.Structure (Residue O)] {E : Type*}
  {P : E → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}

local notation "M₀" => canonicalStructure (L := J) O hO.out P

/-- The relation `x_l = x_a Π_i x_{f(i)}` between coordinates is definable. -/
theorem isRVSet_mul_prod : ∀ {I : Type} (n : ℕ) (f : Fin n → I) (a l : I),
    isRVSet M₀ S {x : I → RV0 O | x l = x a * ∏ i, x (f i)}
  | I, 0, f, a, l => by
    convert isRVSet_eq (S := S) l a using 1
    ext x
    simp
  | I, n + 1, f, a, l => by
    have ih := isRVSet_mul_prod (I := I ⊕ Fin 1) n (fun i => .inl (f i.succ)) (.inr 0) (.inl l)
    have hm := isRVSet_mul (S := S) (I := I ⊕ Fin 1) (.inl a) (.inl (f 0)) (.inr 0)
    have h := isRVSet_project (M := M₀) (S := S) (isRVSet_inter ih hm)
    convert h using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ]
    constructor
    · intro hx
      refine ⟨fun _ => x a * x (f 0), ?_, rfl⟩
      rw [hx]
      exact (mul_assoc (G := RV0 O) _ _ _).symm
    · rintro ⟨y, hy, hy0⟩
      rw [hy, hy0]
      exact mul_assoc (G := RV0 O) _ _ _

end Products

/-! ### Signed labels of products -/

section Labels

local notation "lab" => signedLabel O hO.out

theorem signedLabel_prod {ι : Type*} (s : Finset ι) {f : ι → RV0 O} (hf : ∀ i ∈ s, f i ≠ 0) :
    lab (∏ i ∈ s, f i) = ∏ i ∈ s, lab (f i) := by
  apply WithZero.coe_injective
  rw [signedLabel_coe O hO.out (Finset.prod_ne_zero_iff.mpr hf), map_prod]
  have h := map_prod (WithZero.coeMonoidHom (α := SignedValueGroup O)) (fun i => lab (f i)) s
  simp only [WithZero.coeMonoidHom_apply] at h
  rw [h]
  exact Finset.prod_congr rfl fun i hi => (signedLabel_coe O hO.out (hf i hi)).symm

theorem signedValue_prod {n : ℕ} {t : Fin n → RV0 O} (ht : ∀ i, t i ≠ 0) :
    signedValue O hO.out (∏ i, t i) = ((∏ i, lab (t i) : SignedValueGroup O) :
      WithZero (SignedValueGroup O)) := by
  rw [← signedLabel_prod _ fun i _ => ht i,
    signedLabel_coe O hO.out (Finset.prod_ne_zero_iff.mpr fun i _ => ht i)]

/-- `vrv(a) = vrv(b)` for `b ≠ 0` exactly when `a ≠ 0` and the signed labels agree. -/
theorem signedValue_eq_iff_label {a b : RV0 O} (hb : b ≠ 0) :
    signedValue O hO.out a = signedValue O hO.out b ↔ a ≠ 0 ∧ lab a = lab b := by
  rw [← signedLabel_coe O hO.out hb]
  exact signedValue_eq_coe_iff

/-- The positive residues have signed label `1`. -/
theorem signedLabel_of_positiveResidue {x : RV0 O} (hx : x ∈ positiveResidues) : lab x = 1 := by
  obtain ⟨r, hr, rfl⟩ := hx
  have h := signedLabel_mul_residueRV (t := 1) (WithZero.coe_ne_zero) hr
  rwa [signedLabel_mul O hO.out rv_one_ne_zero (residueRV_ne_zero hr.ne'), signedLabel_one,
    one_mul] at h

theorem ne_zero_of_positiveResidue {x : RV0 O} (hx : x ∈ positiveResidues) : x ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hx
  exact residueRV_ne_zero hr.ne'

theorem eq_mul_jacobian_of_mul_eq {G : Type*} [CommGroup G] {a b c d e : G}
    (h : a * b = c * d * e) : a = c * (b⁻¹ * d) * e := by
  calc a = a * b * b⁻¹ := (mul_inv_cancel_right a b).symm
    _ = c * d * e * b⁻¹ := by rw [h]
    _ = c * (b⁻¹ * d) * e := by simp only [mul_comm, mul_left_comm, mul_assoc]

theorem mul_eq_of_eq_mul_jacobian {G : Type*} [CommGroup G] {a b c d e : G}
    (h : a = c * (b⁻¹ * d) * e) : a * b = c * d * e := by
  rw [h, show c * (b⁻¹ * d) * e * b = c * d * e * (b⁻¹ * b) by
    simp only [mul_comm, mul_left_comm, mul_assoc], inv_mul_cancel, mul_one]

end Labels

/-! ### The graph of a volume form -/

section FormGraph

/-- The graph `{(t, ω(t)) : t ∈ V} ⊆ RV^n × Γ` of a volume form `ω` on `V`. -/
@[expose]
def formGraph {n : ℕ} (V : Set (Fin n → RV0 O)) (ω : (Fin n → RV0 O) → SignedValueGroup O) :
    Set ((Fin n → RV0 O) × (Fin 1 → SignedValueGroup O)) :=
  {q | q.1 ∈ V ∧ q.2 0 = ω q.1}

/-- The pullback of the graph of `ω` is the graph of `ω ∘ vrv`. -/
theorem mixedValuePullback_formGraph {n : ℕ} (V : Set (Fin n → RV0 O))
    (ω : (Fin n → RV0 O) → SignedValueGroup O) :
    mixedValuePullback O hO.out (formGraph V ω) = {w : Fin n ⊕ Fin 1 → RV0 O |
      w ∘ Sum.inl ∈ V ∧ signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)} := by
  ext w
  rw [mem_mixedValuePullback_iff]
  change ((∀ j, w (.inr j) ≠ 0) ∧ (w ∘ Sum.inl ∈ V ∧
    signedLabel O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl))) ↔ _
  rw [mem_ofPred_eq, signedValue_eq_coe_iff]
  constructor
  · rintro ⟨h0, hV, h⟩
    exact ⟨hV, h0 0, h⟩
  · rintro ⟨hV, h0, h⟩
    exact ⟨fun j => by rwa [Fin.fin_one_eq_zero j], hV, h⟩

omit [LinearOrder K] [IsStrictOrderedRing K] hO in
/-- The projection of the graph of `ω` to `RV^n` is `V`. -/
theorem formGraph_projection {n : ℕ} (V : Set (Fin n → RV0 O))
    (ω : (Fin n → RV0 O) → SignedValueGroup O) :
    {t | ∃ γ, (t, γ) ∈ formGraph V ω} = V := by
  ext t
  constructor
  · rintro ⟨γ, h, _⟩
    exact h
  · intro h
    exact ⟨fun _ => ω t, h, rfl⟩

end FormGraph

/-! ### The pieces -/

section Pieces

variable [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)]
  {J JS : Language} [J.Structure K] [J.Structure (Residue O)] [JS.Structure (SignedValueGroup O)]
  {P : F → RV0 O → RV0 O} {S : SortedSubstructure (canonicalStructure (L := J) O hO.out P)}
  {A : Set (SignedValueGroup O)}
  {v : Additive (PositiveRV O) →ₗ[F] Additive O.ValueGroupˣ}
  (hv : ∀ x, v x = Additive.ofMul (positiveValueMap O x.toMul))
  (powers : ∀ e (x : Additive (PositiveRV O)), positiveRVToRV0 O (e • x).toMul =
    P e (positiveRVToRV0 O x.toMul))

local notation "M₀" => canonicalStructure (L := J) O hO.out P
local notation "lab" => signedLabel O hO.out

include hv powers in
/-- The signed label of a power of a positive element depends only on its signed label. -/
theorem signedLabel_power_congr (e : F) {a a' : RV0 O} (ha : IsPositiveRV O a)
    (ha' : IsPositiveRV O a') (h : lab a = lab a') : lab (P e a) = lab (P e a') := by
  obtain ⟨x, rfl⟩ := exists_positiveRV_of_positive O ha
  obtain ⟨x', rfl⟩ := exists_positiveRV_of_positive O ha'
  have hlab (y : PositiveRV O) :
      lab (positiveRVToRV0 O y) = positiveValueLabel O (v (Additive.ofMul y)) := by
    rw [hv]
    exact signedLabel_code O hO.out y
  have hP (y : PositiveRV O) :
      P e (positiveRVToRV0 O y) = positiveRVToRV0 O (e • Additive.ofMul y).toMul := by
    have h := powers e (Additive.ofMul y)
    rw [toMul_ofMul] at h
    exact h.symm
  rw [hlab, hlab] at h
  have hvx := positiveValueLabel_injective h
  rw [hP, hP, hlab, hlab, ofMul_toMul, ofMul_toMul, map_smul, map_smul, hvx]

variable {n : ℕ} {V : Set (Fin n → RV0 O)} {ω : (Fin n → RV0 O) → SignedValueGroup O}

/-- The residue coordinates of a point of `RV^n` in a piece. -/
@[expose]
def FiberedPiece.upart {A' : Set ((Fin n → RV0 O) × (Fin 1 → SignedValueGroup O))}
    (p : FiberedPiece S A') (t : Fin n → RV0 O) : Fin p.residueDim → RV0 O :=
  t ∘ Fin.cast p.dim_eq ∘ Fin.castAdd p.valueDim

/-- The value coordinates of a point of `RV^n` in a piece. -/
@[expose]
def FiberedPiece.zpart {A' : Set ((Fin n → RV0 O) × (Fin 1 → SignedValueGroup O))}
    (p : FiberedPiece S A') (t : Fin n → RV0 O) : Fin p.valueDim → RV0 O :=
  t ∘ Fin.cast p.dim_eq ∘ Fin.natAdd p.residueDim

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem FiberedPiece.combine_upart_zpart
    {A' : Set ((Fin n → RV0 O) × (Fin 1 → SignedValueGroup O))} (p : FiberedPiece S A')
    (t : Fin n → RV0 O) : combine (p.upart t) (p.zpart t) ∘ Fin.cast p.dim_eq.symm = t := by
  have h := combine_eta (t ∘ Fin.cast p.dim_eq)
  change combine ((t ∘ Fin.cast p.dim_eq) ∘ Fin.castAdd p.valueDim)
    ((t ∘ Fin.cast p.dim_eq) ∘ Fin.natAdd p.residueDim) ∘ Fin.cast p.dim_eq.symm = t
  rw [h]
  funext i
  simp

variable (p : FiberedPiece S (formGraph V ω))

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- The residue coordinates of a point of the domain of a piece are in `U'`, and its value
coordinates followed by any `r` with `vrv(r) = ω(ρ(t))` are in `I^♯`. -/
theorem FiberedPiece.mem_of_domain (himg : p.map '' p.domain ⊆ V) {t : Fin n → RV0 O}
    (ht : t ∈ p.domain) {r : RV0 O} (hr : r ≠ 0) (hrt : lab r = ω (p.map t)) :
    p.upart t ∈ p.residueSet ∧ combine (p.zpart t) (fun _ => r) ∈ valuePullback p.valueSet := by
  have h := (p.product (p.upart t) (p.zpart t) (fun _ => r)).mp
  rw [p.combine_upart_zpart] at h
  exact h ⟨ht, fun _ => hr, himg ⟨t, ht, rfl⟩, hrt⟩

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem FiberedPiece.upart_mem (himg : p.map '' p.domain ⊆ V) {t : Fin n → RV0 O}
    (ht : t ∈ p.domain) : p.upart t ∈ p.residueSet := by
  obtain ⟨r, hr, hrt⟩ := signedLabel_rep O hO.out (ω (p.map t))
  exact (p.mem_of_domain himg ht hr hrt).1

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- A point whose residue coordinates are in `U'` and whose value coordinates have the signed
labels of those of a point of the domain is in the domain, with the same value of `ω ∘ ρ`. -/
theorem FiberedPiece.transfer (himg : p.map '' p.domain ⊆ V) {t t' : Fin n → RV0 O}
    (ht : t ∈ p.domain) (hu : p.upart t' ∈ p.residueSet) (hz : ∀ j, p.zpart t' j ≠ 0)
    (hlab : lab ∘ p.zpart t' = lab ∘ p.zpart t) :
    t' ∈ p.domain ∧ ω (p.map t') = ω (p.map t) := by
  obtain ⟨r, hr, hrt⟩ := signedLabel_rep O hO.out (ω (p.map t))
  have hI := (p.mem_of_domain himg ht hr hrt).2
  have hc : combine (p.zpart t') (fun _ => r) ∈ valuePullback p.valueSet := by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [combine_castAdd]
        exact hz i
      · rw [combine_natAdd]
        exact hr
    · have h2 := hI.2
      change lab ∘ combine (p.zpart t) (fun _ => r) ∈ p.valueSet at h2
      change lab ∘ combine (p.zpart t') (fun _ => r) ∈ p.valueSet
      rw [comp_combine] at h2 ⊢
      rwa [hlab]
  have h := (p.product (p.upart t') (p.zpart t') (fun _ => r)).mpr ⟨hu, hc⟩
  rw [p.combine_upart_zpart] at h
  exact ⟨h.1, h.2.2.2.symm.trans hrt⟩

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- The signed labels of a point of the domain: `1` on the residue coordinates. -/
theorem FiberedPiece.label_of_domain (himg : p.map '' p.domain ⊆ V) {t : Fin n → RV0 O}
    (ht : t ∈ p.domain) :
    lab ∘ t = combine (fun _ => 1) (lab ∘ p.zpart t) ∘ Fin.cast p.dim_eq.symm := by
  conv_lhs => rw [← p.combine_upart_zpart t]
  rw [← Function.comp_assoc, comp_combine]
  congr 2
  funext j
  exact signedLabel_of_positiveResidue (p.residueSet_pos _ (p.upart_mem himg ht) j)

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
theorem FiberedPiece.label_congr (himg : p.map '' p.domain ⊆ V) {t t' : Fin n → RV0 O}
    (ht : t ∈ p.domain) (ht' : t' ∈ p.domain) (hlab : lab ∘ p.zpart t = lab ∘ p.zpart t') :
    lab ∘ t = lab ∘ t' := by
  rw [p.label_of_domain himg ht, p.label_of_domain himg ht', hlab]

include hv powers in
/-- On a monomial piece, the signed labels of `ρ(t)` depend only on those of `t`. -/
theorem monomial_label_congr {V' : Set (Fin n → RV0 O)} {ρ : (Fin n → RV0 O) → Fin n → RV0 O}
    (hmono : MonomialOn S V' ρ) {t t' : Fin n → RV0 O} (ht : t ∈ V') (ht' : t' ∈ V')
    (hlab : lab ∘ t = lab ∘ t') : lab ∘ ρ t = lab ∘ ρ t' := by
  obtain ⟨hpos, M, c, _, _, hc0, hρ⟩ := hmono
  have hne (s : Fin n → RV0 O) (hs : s ∈ V') (i : Fin n) : ∀ j ∈ Finset.univ, P (M i j) (s j) ≠ 0 :=
    fun j _ => (isPositiveRV_power powers _ (hpos s hs j)).ne_zero
  funext i
  simp only [Function.comp_apply, hρ t ht, hρ t' ht']
  rw [signedLabel_mul' (hc0 i) (Finset.prod_ne_zero_iff.mpr (hne t ht i)),
    signedLabel_mul' (hc0 i) (Finset.prod_ne_zero_iff.mpr (hne t' ht' i)),
    signedLabel_prod _ (hne t ht i), signedLabel_prod _ (hne t' ht' i)]
  congr 1
  exact Finset.prod_congr rfl fun j _ => signedLabel_power_congr hv powers _ (hpos t ht j)
    (hpos t' ht' j) (congrFun hlab j)

/-- The volume form `ω(ρ(t)) · jcb_Γ ρ(t) · vrv(ε)` on the domain of a piece. -/
@[expose]
def transportedForm (ρ : (Fin n → RV0 O) → Fin n → RV0 O) (ω : (Fin n → RV0 O) → SignedValueGroup O)
    (ε : RV0 O) (t : Fin n → RV0 O) : SignedValueGroup O :=
  ω (ρ t) * valueJacobian O (fun i => lab (t i)) (fun i => lab (ρ t i)) * lab ε

include hv powers in
/-- On a monomial piece, the transported volume form depends only on the signed labels of the
value coordinates. -/
theorem FiberedPiece.transportedForm_congr (hmono : MonomialOn S p.domain p.map)
    (himg : p.map '' p.domain ⊆ V) (ε : RV0 O) {t t' : Fin n → RV0 O} (ht : t ∈ p.domain)
    (ht' : t' ∈ p.domain) (hlab : lab ∘ p.zpart t = lab ∘ p.zpart t') :
    transportedForm p.map ω ε t = transportedForm p.map ω ε t' := by
  have hz : ∀ j, p.zpart t j ≠ 0 := fun j => (hmono.1 t ht _).ne_zero
  have hω := (p.transfer himg ht' (p.upart_mem himg ht) hz hlab).2
  have hl := p.label_congr himg ht ht' hlab
  have hρ := monomial_label_congr hv powers hmono ht ht' hl
  have hl' : (fun i => lab (t i)) = fun i => lab (t' i) := hl
  have hρ' : (fun i => lab (p.map t i)) = fun i => lab (p.map t' i) := hρ
  unfold transportedForm
  rw [hω, hl', hρ']

/-- The set `I ⊆ Γ^{n - k'}` of the signed labels of the value coordinates of the domain. -/
@[expose]
def FiberedPiece.valueLabels : Set (Fin p.valueDim → SignedValueGroup O) :=
  (fun t => lab ∘ p.zpart t) '' p.domain

/-- The volume form `σ` on `I`. -/
@[expose]
def FiberedPiece.valueForm (ε : RV0 O) (δ : p.valueLabels) : SignedValueGroup O :=
  transportedForm p.map ω ε δ.property.choose

include hv powers in
theorem FiberedPiece.valueForm_eq (hmono : MonomialOn S p.domain p.map)
    (himg : p.map '' p.domain ⊆ V) (ε : RV0 O) (δ : p.valueLabels) {t : Fin n → RV0 O}
    (ht : t ∈ p.domain) (hδ : δ.val = lab ∘ p.zpart t) :
    p.valueForm ε δ = transportedForm p.map ω ε t := by
  obtain ⟨hs, hsδ⟩ := δ.property.choose_spec
  exact p.transportedForm_congr hv powers hmono himg ε hs ht (hsδ.trans hδ)

/-! #### Definability -/

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- The transported volume form is definable. -/
theorem isRVSet_transportedForm {V' : Set (Fin n → RV0 O)} {ρ : (Fin n → RV0 O) → Fin n → RV0 O}
    (hρ : isRVSet M₀ S {w : Fin n ⊕ Fin n → RV0 O | w ∘ Sum.inl ∈ V' ∧
      w ∘ Sum.inr = ρ (w ∘ Sum.inl)})
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hnzV : ∀ x ∈ V, ∀ i, x i ≠ 0) (hnz' : ∀ x ∈ V', ∀ i, x i ≠ 0) (himg : ρ '' V' ⊆ V)
    {ε : RV0 O} (hε : ε ∈ S.carrier .rv) (hε0 : ε ≠ 0) :
    isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V' ∧
      signedValue O hO.out (w (.inr 0)) = transportedForm ρ ω ε (w ∘ Sum.inl)} := by
  -- coordinates: `t`, `w₀`; then `t' = ρ(t)` and `r₀, q₁ = r₀ Π t', q₂ = w₀ Π t, q₃ = q₁ ε, ε`
  let I := (Fin n ⊕ Fin 1) ⊕ (Fin n ⊕ Fin 5)
  let tI : Fin n → I := fun i => .inl (.inl i)
  let wI : I := .inl (.inr 0)
  let sI : Fin n → I := fun i => .inr (.inl i)
  let aI : Fin 5 → I := fun k => .inr (.inr k)
  have C1 := isRVSet_precomp (M := M₀) (S := S) (Sum.elim tI sI) hρ
  have C2 := isRVSet_precomp (M := M₀) (S := S) (Sum.elim sI fun _ => aI 0) hω
  have C3 := isRVSet_mul_prod (S := S) n sI (aI 0) (aI 1)
  have C4 := isRVSet_mul_prod (S := S) n tI wI (aI 2)
  have C5 := isRVSet_eq_param (S := S) (aI 4) ε hε
  have C6 := isRVSet_mul (S := S) (aI 1) (aI 4) (aI 3)
  have C7 := isRVSet_signedValue_eq (S := S) (aI 2) (aI 3)
  have h := isRVSet_project (M := M₀) (S := S) (isRVSet_inter (isRVSet_inter (isRVSet_inter
    (isRVSet_inter (isRVSet_inter (isRVSet_inter C1 C2) C3) C4) C5) C6) C7)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨ht, hsv⟩
    set t := x ∘ Sum.inl with ht_def
    have hρV : ρ t ∈ V := himg ⟨t, ht, rfl⟩
    obtain ⟨r, hr⟩ := exists_signedValue_eq (ω (ρ t))
    refine ⟨Sum.elim (ρ t) ![r, r * ∏ i, ρ t i, x (.inr 0) * ∏ i, t i, (r * ∏ i, ρ t i) * ε, ε],
      ⟨⟨⟨⟨⟨⟨⟨ht, rfl⟩, ⟨hρV, hr⟩⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩⟩
    change signedValue O hO.out (x (.inr 0) * ∏ i, t i) =
      signedValue O hO.out ((r * ∏ i, ρ t i) * ε)
    have htn : ∀ i, t i ≠ 0 := hnz' t ht
    have hρn : ∀ i, ρ t i ≠ 0 := hnzV _ hρV
    rw [map_mul, map_mul, map_mul, signedValue_prod htn, signedValue_prod hρn, hsv, hr,
      ← signedLabel_coe O hO.out hε0, ← WithZero.coe_mul, ← WithZero.coe_mul, ← WithZero.coe_mul,
      WithZero.coe_inj]
    exact mul_eq_of_eq_mul_jacobian rfl
  · rintro ⟨y, ⟨⟨⟨⟨⟨⟨ht, hy⟩, ⟨hyV, hr⟩⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    change x ∘ Sum.inl ∈ V' at ht
    have hy' : y ∘ Sum.inl = ρ (x ∘ Sum.inl) := hy
    change y ∘ Sum.inl ∈ V at hyV
    change signedValue O hO.out (y (.inr 0)) = ω (y ∘ Sum.inl) at hr
    change y (.inr 1) = y (.inr 0) * ∏ i, y (.inl i) at h3
    change y (.inr 2) = x (.inr 0) * ∏ i, x (.inl i) at h4
    change y (.inr 4) = ε at h5
    change y (.inr 3) = y (.inr 1) * y (.inr 4) at h6
    change signedValue O hO.out (y (.inr 2)) = signedValue O hO.out (y (.inr 3)) at h7
    refine ⟨ht, ?_⟩
    set t := x ∘ Sum.inl with ht_def
    have htn : ∀ i, t i ≠ 0 := hnz' t ht
    have hρn : ∀ i, y (.inl i) ≠ 0 := hnzV _ hyV
    rw [h4, h6, h3, h5, map_mul, map_mul, map_mul, signedValue_prod (t := fun i => x (.inl i)) htn,
      signedValue_prod (t := fun i => y (.inl i)) hρn, hr,
      ← signedLabel_coe O hO.out hε0] at h7
    have hx0 : x (.inr 0) ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, ← WithZero.coe_mul, ← WithZero.coe_mul] at h7
      exact WithZero.zero_ne_coe h7
    rw [← signedLabel_coe O hO.out hx0, ← WithZero.coe_mul, ← WithZero.coe_mul,
      ← WithZero.coe_mul, WithZero.coe_inj] at h7
    rw [← signedLabel_coe O hO.out hx0, WithZero.coe_inj, eq_mul_jacobian_of_mul_eq h7]
    unfold transportedForm valueJacobian
    rw [← hy']
    rfl

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- The pullback `I^♯` of the set of value labels is definable. -/
theorem FiberedPiece.isRVSet_sharp_valueLabels (hnzD : ∀ t ∈ p.domain, ∀ i, t i ≠ 0) :
    isRVSet M₀ S (sharp M₀ lab p.valueLabels) := by
  have D1 := isRVSet_precomp (M := M₀) (S := S)
    (Sum.inr : Fin n → Fin p.valueDim ⊕ Fin n) p.domain_definable
  have D2 (j : Fin p.valueDim) := isRVSet_signedValue_eq (S := S)
    (I := Fin p.valueDim ⊕ Fin n) (.inl j) (.inr (Fin.cast p.dim_eq (Fin.natAdd p.residueDim j)))
  have h := isRVSet_project (M := M₀) (S := S) (isRVSet_inter D1 (isRVSet_iInter D2))
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hz, t, ht, hlab⟩
    refine ⟨t, ht, fun j => ?_⟩
    exact (signedValue_eq_iff_label (a := z j) (b := p.zpart t j) (hnzD t ht _)).mpr
      ⟨hz j, (congrFun hlab j).symm⟩
  · rintro ⟨t, ht, hj⟩
    have hj' (j : Fin p.valueDim) := (signedValue_eq_iff_label
      (hnzD t ht (Fin.cast p.dim_eq (Fin.natAdd _ j)))).mp (hj j)
    exact ⟨fun j => (hj' j).1, t, ht, funext fun j => ((hj' j).2).symm⟩

include hv powers in
/-- The pullback of the graph of the volume form `σ` on `I` is definable. -/
theorem FiberedPiece.isRVSet_sharp_valueFormGraph (hmono : MonomialOn S p.domain p.map)
    (himg : p.map '' p.domain ⊆ V) (ε : RV0 O)
    (htr : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ p.domain ∧
      signedValue O hO.out (w (.inr 0)) = transportedForm p.map ω ε (w ∘ Sum.inl)}) :
    isRVSet M₀ S (sharp M₀ lab {v : Fin (p.valueDim + 1) → SignedValueGroup O |
      ∃ x : p.valueLabels, x.val = Fin.init v ∧ v (Fin.last p.valueDim) = p.valueForm ε x}) := by
  have hnzD : ∀ t ∈ p.domain, ∀ i, t i ≠ 0 := fun t ht i => (hmono.1 t ht i).ne_zero
  have E1 := isRVSet_precomp (M := M₀) (S := S)
    (Sum.elim (Sum.inr : Fin n → Fin (p.valueDim + 1) ⊕ Fin n)
      fun _ => Sum.inl (Fin.last p.valueDim)) htr
  have E2 (j : Fin p.valueDim) := isRVSet_signedValue_eq (S := S)
    (I := Fin (p.valueDim + 1) ⊕ Fin n) (.inl (Fin.castSucc j))
    (.inr (Fin.cast p.dim_eq (Fin.natAdd p.residueDim j)))
  have h := isRVSet_project (M := M₀) (S := S) (isRVSet_inter E1 (isRVSet_iInter E2))
  convert h using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hw, x, hx, hlast⟩
    obtain ⟨ht, hlab⟩ := x.property.choose_spec
    refine ⟨x.property.choose, ⟨ht, ?_⟩, fun j => ?_⟩
    · change signedValue O hO.out (w (Fin.last _)) = _
      rw [← signedLabel_coe O hO.out (hw _)]
      exact congrArg _ hlast
    · exact (signedValue_eq_iff_label (a := w (Fin.castSucc j))
        (b := p.zpart x.property.choose j) (hnzD _ ht _)).mpr
        ⟨hw _, (congrFun (hlab.trans hx) j).symm⟩
  · rintro ⟨t, ⟨ht, hsv⟩, hj⟩
    change t ∈ p.domain at ht
    have hj' (j : Fin p.valueDim) := (signedValue_eq_iff_label
      (hnzD t ht (Fin.cast p.dim_eq (Fin.natAdd _ j)))).mp (hj j)
    have hlast := signedValue_eq_coe_iff.mp hsv
    refine ⟨fun i => Fin.lastCases (motive := fun i => w i ≠ 0) hlast.1 (fun j => (hj' j).1) i,
      ⟨lab ∘ p.zpart t, t, ht, rfl⟩, funext fun j => ((hj' j).2).symm, ?_⟩
    change lab (w (Fin.last _)) = _
    rw [p.valueForm_eq hv powers hmono himg ε _ ht rfl]
    exact hlast.2

omit [Field F] [Module F (Additive (PositiveRV O))] [Module F (Additive O.ValueGroupˣ)] in
/-- The base contains an element whose signed value is the sign of a given nonzero residue. -/
theorem exists_base_sign (neg : rv O (-1) ∈ S.carrier .rv) {d : Residue O} (hd : d ≠ 0) :
    ∃ ε ∈ S.carrier .rv, signedValue O hO.out ε = signedValue O hO.out (residueRV O d) := by
  rcases lt_or_gt_of_ne hd with h | h
  · refine ⟨rv O (-1), neg, ?_⟩
    have hd' : d = -(-d) := (neg_neg d).symm
    rw [hd', residueRV_neg, map_mul, signedValue_residueRV_of_pos (neg_pos.mpr h), map_one,
      WithZero.coe_one, mul_one]
  · refine ⟨1, one_mem_base, ?_⟩
    rw [signedValue_residueRV_of_pos h, map_one, map_one, WithZero.coe_one]

/-! #### The isomorphism -/

variable (defSharp : ∀ {k} {D : Set (Fin k → SignedValueGroup O)}, A.Definable JS D →
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D))
  (reflect : ∀ {k} {D : Set (Fin k → SignedValueGroup O)},
    isRVSet (canonicalStructure (L := J) O hO.out P) S
      (sharp (canonicalStructure (L := J) O hO.out P) (signedLabel O hO.out) D) →
    A.Definable JS D)
  (laws : OrdinaryRVProjectionLaws (canonicalStructure (L := J) O hO.out P))
  (sat : RVCountableSaturation S)

set_option maxHeartbeats 1600000 in
include hv powers reflect laws sat in
/-- **A monomial piece of Lemma 3.17 is a product.** For a piece `ρ : V' → V` of the
decomposition of the graph of `ω`, the class of `(ρ(V'), ω)` is `[(U', 1)] · [(I, σ)^♯]`. -/
theorem FiberedPiece.cls_eq_mul [LinearOrder F] (pd : PowerDerivatives O P)
    (neg : rv O (-1) ∈ S.carrier .rv) (hnzV : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (hω : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ V ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)})
    (hmono : MonomialOn S p.domain p.map) (himg : p.map '' p.domain ⊆ V)
    (hB : isRVSet M₀ S (p.map '' p.domain)) (hnzB : ∀ x ∈ p.map '' p.domain, ∀ i, x i ≠ 0)
    (hωB : isRVSet M₀ S {w : Fin n ⊕ Fin 1 → RV0 O | w ∘ Sum.inl ∈ p.map '' p.domain ∧
      signedValue O hO.out (w (.inr 0)) = ω (w ∘ Sum.inl)}) :
    ∃ (I : Set (Fin p.valueDim → SignedValueGroup O)) (hI : A.Definable JS I)
      (σ : I → SignedValueGroup O)
      (hσ : A.Definable JS {v : Fin (p.valueDim + 1) → SignedValueGroup O |
        ∃ x : I, x.val = Fin.init v ∧ v (Fin.last p.valueDim) = σ x}),
      I = p.valueLabels ∧ (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet _ hB hnzB ω hωB) =
        (muGammaRV M₀ S).cls (MuGammaRVObject.ofSet p.residueSet p.residueSet_definable
          (fun x hx i => ne_zero_of_positiveResidue (p.residueSet_pos x hx i)) (fun _ => 1)
          (isRVSet_unitForm p.residueSet_definable)) *
        (muGammaRV M₀ S).cls (sharpObject defSharp hI σ hσ) := by
  classical
  have hmono' := hmono
  obtain ⟨hpos, M, c, hdet0, _, hc0, hρ⟩ := hmono'
  have hnzD : ∀ t ∈ p.domain, ∀ i, t i ≠ 0 := fun t ht i => (hpos t ht i).ne_zero
  have hd0 : pd.embed M.det ≠ 0 := (map_ne_zero pd.embed).mpr hdet0
  obtain ⟨ε, hεS, hε⟩ := exists_base_sign neg hd0
  have hεs := hε.trans (signedValue_residueRV_of_ne_zero hd0)
  have hε0 : ε ≠ 0 := (signedValue_eq_coe_iff.mp hεs).1
  have hεlab := (signedValue_eq_coe_iff.mp hεs).2
  have htr := isRVSet_transportedForm p.map_definable hω hnzV hnzD himg hεS hε0
  have hI : A.Definable JS p.valueLabels := reflect (p.isRVSet_sharp_valueLabels hnzD)
  have hσ := reflect (p.isRVSet_sharp_valueFormGraph hv powers hmono himg ε htr)
  refine ⟨p.valueLabels, hI, p.valueForm ε, hσ, rfl, ?_⟩
  have hnzU : ∀ x ∈ p.residueSet, ∀ i, x i ≠ 0 :=
    fun x hx i => ne_zero_of_positiveResidue (p.residueSet_pos x hx i)
  let U := MuGammaRVObject.ofSet p.residueSet p.residueSet_definable hnzU (fun _ => 1)
    (isRVSet_unitForm p.residueSet_definable)
  let W := sharpObject defSharp hI (p.valueForm ε) hσ
  let X := (U.prod W).relabel (finCongr p.dim_eq)
  let τ (w : Fin (p.residueDim + p.valueDim) → RV0 O) : Fin n → RV0 O :=
    w ∘ Fin.cast p.dim_eq.symm
  have hup (w : Fin (p.residueDim + p.valueDim) → RV0 O) :
      p.upart (τ w) = w ∘ finSumFinEquiv ∘ Sum.inl := by
    funext j
    simp [FiberedPiece.upart, τ]
  have hzp (w : Fin (p.residueDim + p.valueDim) → RV0 O) :
      p.zpart (τ w) = w ∘ finSumFinEquiv ∘ Sum.inr := by
    funext j
    simp [FiberedPiece.zpart, τ]
  have hτ (t : Fin n → RV0 O) : τ (t ∘ Fin.cast p.dim_eq) = t := by
    funext i
    simp [τ]
  have memX (w : Fin (p.residueDim + p.valueDim) → RV0 O) : w ∈ X.carrier ↔ τ w ∈ p.domain := by
    constructor
    · rintro ⟨hu, hz, t, ht, hlab⟩
      refine (p.transfer himg ht ?_ ?_ ?_).1
      · rw [hup]
        exact hu
      · rw [hzp]
        exact hz
      · rw [hzp]
        exact hlab.symm
    · intro h
      refine ⟨?_, fun j => ?_, τ w, h, ?_⟩
      · have h1 := p.upart_mem himg h
        rw [hup] at h1
        exact h1
      · have h3 : p.zpart (τ w) j ≠ 0 := hnzD _ h _
        rw [hzp] at h3
        exact h3
      · exact congrArg (fun z => lab ∘ z) (hzp w)
  have hlabX (x : X.carrier) : (X.label x : Fin n → RV0 O) = τ x.val := by
    have h := prod_setRVObject_label (S := S) p.residueSet_definable (defSharp hI) hnzU
      sharp_nonzero x
    exact congrArg (fun f => f ∘ (finCongr p.dim_eq).symm) h
  let f : X.carrier → p.map '' p.domain := fun x =>
    ⟨p.map (τ x.val), mem_image_of_mem p.map ((memX _).mp x.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h1 : p.map (τ x.val) = p.map (τ y.val) := congrArg Subtype.val hxy
      have h2 := p.injOn ((memX _).mp x.property) ((memX _).mp y.property) h1
      apply Subtype.ext
      funext i
      have h3 := congrFun h2 (Fin.cast p.dim_eq i)
      simpa [τ] using h3
    · rintro ⟨_, t, ht, rfl⟩
      refine ⟨⟨t ∘ Fin.cast p.dim_eq, (memX _).mpr ?_⟩, ?_⟩
      · rw [hτ]
        exact ht
      · apply Subtype.ext
        change p.map (τ (t ∘ Fin.cast p.dim_eq)) = p.map t
        rw [hτ]
  let Fe := Equiv.ofBijective f hf
  have hiso : X.Isomorphic (MuGammaRVObject.ofSet _ hB hnzB ω hωB) := by
    refine MuGammaRVObject.isomorphic_of_graph laws sat X _ Fe ?_ (scaledMonomial O P c M 1)
      (fun x => ?_) (fun _ => M.map pd.embed)
      (fun _ => signTypeUnitToInt (if 0 < pd.embed M.det then 1 else -1))
      (fun x _ => ?_) (fun x _ => ?_) (fun x => ?_)
    · have hG : isRVSet M₀ S {w : Fin X.arity ⊕ Fin n → RV0 O |
          ∃ x : X.carrier, x.val = w ∘ Sum.inl ∧ (Fe x).val = w ∘ Sum.inr} := by
        have h := isRVSet_precomp (M := M₀) (S := S)
          (Sum.map (Fin.cast p.dim_eq.symm) id : Fin n ⊕ Fin n → Fin X.arity ⊕ Fin n)
          p.map_definable
        convert h using 1
        ext w
        change (∃ x : X.carrier, x.val = w ∘ Sum.inl ∧ (Fe x).val = w ∘ Sum.inr) ↔
          ((w ∘ Sum.inl) ∘ Fin.cast p.dim_eq.symm ∈ p.domain ∧
            w ∘ Sum.inr = p.map ((w ∘ Sum.inl) ∘ Fin.cast p.dim_eq.symm))
        constructor
        · rintro ⟨x, hx, hFx⟩
          refine ⟨?_, ?_⟩
          · rw [← hx]
            exact (memX _).mp x.property
          · rw [← hFx, ← hx]
            rfl
        · rintro ⟨h1, h2⟩
          exact ⟨⟨w ∘ Sum.inl, (memX _).mpr h1⟩, rfl, h2.symm⟩
      exact hG
    · rw [hlabX x]
      change p.map (τ x.val) = scaledMonomial O P c M 1 (τ x.val)
      rw [hρ _ ((memX _).mp x.property)]
      funext i
      unfold scaledMonomial
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      exact congrArg _ (mul_one (M := RV0 O) _).symm
    · rw [hlabX x]
      exact hasNormalizedPartials_scaledMonomial powers pd hc0 M 1 (fun j => by
        convert hpos _ ((memX _).mp x.property) j using 1
        exact mul_one (M := RV0 O) _)
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact signedValue_residueRV_of_ne_zero hd0
    · have hx := (memX _).mp x.property
      rw [hlabX x]
      change 1 * sharpForm (p.valueForm ε) (p.zpart (τ x.val)) =
        ω (p.map (τ x.val)) * valueJacobian O (fun i => lab (τ x.val i))
          (fun i => lab (p.map (τ x.val) i)) *
          signElement O (signTypeUnitToInt (if 0 < pd.embed M.det then 1 else -1))
      rw [one_mul, sharpForm_of_mem (p.valueForm ε) (t := p.zpart (τ x.val)) ⟨τ x.val, hx, rfl⟩,
        p.valueForm_eq hv powers hmono himg ε _ hx rfl, ← hεlab]
      rfl
  rw [← cls_prod laws sat, ← cls_relabel_cast laws sat p.dim_eq]
  exact (GradedScissors.cls_eq_of_iso (C := muGammaRV M₀ S) hiso).symm

end Pieces

end IntegrationTCVF.Section3
