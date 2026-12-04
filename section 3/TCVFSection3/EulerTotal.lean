module

public import TCVFSection3.RetractionTarget

/-!
# §3.2 · The Euler integral `ε : fn(|Γ|, ℤ) → ℤ`

The total integral `ε(f) = ∫ f dχ` of a function of `fn(V, ℤ)` is a ring homomorphism for the
convolution product (`EulerFn.totalIntegral`): `ε(f * g) = ∫∫ f(a) g(t - a) dχ(a) dχ(t)`, and the
change of variables `(a, t) ↦ (a, t - a)` with the Fubini formula gives `ε(f) ε(g)`
(`EulerFn.integral_mul`). It takes the values `ε(p_s) = 1` (`totalIntegral_pt`),
`ε(q) = χ(0, ∞)` on every ray (`totalIntegral_lowRay`), and `ε = -1` on every bounded open interval
(`totalIntegral_ioo`).

Applied to the coefficients, it gives the ring homomorphism `B → ℤ[X]`, `(a, Σ f_k X^k) ↦
Σ ε(f_k) X^k` (`eulerPoly`), which realizes the identification of Notation 3.28: it sends
`p_γ - p₀` and `(o_γ + p₀) X` to `0`, and `p₀ X^k` to `X^k`. It sends the part of degree `k` of `B`
to `ℤ X^k` (`eulerPoly_mem_homogPart`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open FirstOrder FirstOrder.Language Set Polynomial

/-! ### The total integral -/

section Total

variable {V : Type*} [AddCommGroup V] [LinearOrder V] {J : Language} [J.Structure V]
  {G : AddSubgroup V}

namespace EulerFn

variable {χ : EulerCharacteristic V J} {hV : OrderedValueData J G}

/-- A function of `fn(V, ℤ)` is integrable. -/
theorem integrable (f : EulerFn χ hV) :
    IsConstructible J (Set.univ : Set V) (fun x : Fin 1 → V => f.toFun (x 0)) :=
  f.comp_constructible (Set.DefinableFun.proj J)

/-- **`ε(f * g) = ε(f) ε(g)`**: by the Fubini formula and the change of variables
`(a, t) ↦ (a, t - a)`. -/
theorem integral_mul (f g : EulerFn χ hV) :
    χ.integral (fun y : Fin 1 → V => (f * g).toFun (y 0)) =
      χ.integral (fun x : Fin 1 → V => f.toFun (x 0)) *
        χ.integral (fun x : Fin 1 → V => g.toFun (x 0)) := by
  let Φ : (Fin 1 ⊕ Fin 1 → V) → ℤ := fun w =>
    f.toFun (w (Sum.inl 0)) * g.toFun (w (Sum.inr 0) - w (Sum.inl 0))
  let Ψ : (Fin 1 ⊕ Fin 1 → V) → ℤ := fun w => f.toFun (w (Sum.inl 0)) * g.toFun (w (Sum.inr 0))
  have hsub : (Set.univ : Set V).DefinableFun J
      (fun w : Fin 1 ⊕ Fin 1 → V => w (Sum.inr 0) - w (Sum.inl 0)) :=
    hV.sub' (Set.subset_univ _) (Set.DefinableFun.proj J) (Set.DefinableFun.proj J)
  have hΦ : IsConstructible J (Set.univ : Set V) Φ :=
    (f.comp_constructible (Set.DefinableFun.proj J)).mul (g.comp_constructible hsub)
  have hΨ : IsConstructible J (Set.univ : Set V) Ψ :=
    (f.comp_constructible (Set.DefinableFun.proj J)).mul
      (g.comp_constructible (Set.DefinableFun.proj J))
  -- the shear `(a, t) ↦ (a, t - a)`
  let e : (Fin 1 ⊕ Fin 1 → V) ≃ (Fin 1 ⊕ Fin 1 → V) :=
    { toFun := fun w => Sum.elim (fun _ => w (Sum.inl 0)) (fun _ => w (Sum.inr 0) - w (Sum.inl 0))
      invFun := fun w => Sum.elim (fun _ => w (Sum.inl 0)) (fun _ => w (Sum.inr 0) + w (Sum.inl 0))
      left_inv := fun w => funext fun i => by
        rcases i with i | i <;> fin_cases i <;> simp
      right_inv := fun w => funext fun i => by
        rcases i with i | i <;> fin_cases i <;> simp }
  have he : (Set.univ : Set V).DefinableMap J e := by
    intro i
    rcases i with i | i
    · exact Set.DefinableFun.proj J
    · exact hsub
  have hcomp : Ψ ∘ e = Φ := by
    funext w
    simp only [Function.comp_apply, Φ, Ψ, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hchange := χ.integral_comp_equiv e (definable_graph_of_definableMap he) hΨ (hcomp ▸ hΦ)
  rw [hcomp] at hchange
  have hl : χ.integral (fun y : Fin 1 → V => (f * g).toFun (y 0)) = χ.integral Φ := by
    rw [χ.integral_sum_elim hΦ]
    rfl
  have hr : χ.integral Ψ = χ.integral (fun x : Fin 1 → V => f.toFun (x 0)) *
      χ.integral (fun x : Fin 1 → V => g.toFun (x 0)) := by
    rw [χ.integral_sum_elim hΨ]
    have hin : ∀ y : Fin 1 → V, (χ.integral fun x : Fin 1 → V => Ψ (Sum.elim x y)) =
        g.toFun (y 0) * χ.integral (fun x : Fin 1 → V => f.toFun (x 0)) := fun y => by
      rw [← χ.integral_smul (g.toFun (y 0)) f.integrable]
      congr 1
      funext x
      exact mul_comm _ _
    simp_rw [hin, mul_comm _ (χ.integral fun x : Fin 1 → V => f.toFun (x 0))]
    exact χ.integral_smul _ g.integrable
  rw [hl, hchange, hr]

variable (χ hV) in
/-- **The total integral `ε(f) = ∫ f dχ`**, a ring homomorphism `fn(V, ℤ) → ℤ`. -/
@[expose]
def totalIntegral : EulerFn χ hV →+* ℤ where
  toFun f := χ.integral fun x : Fin 1 → V => f.toFun (x 0)
  map_one' := by
    have hD : (Set.univ : Set V).Definable J {a : Fin 1 → V | a 0 = 0} :=
      (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ 0)
    change χ.integral (fun x : Fin 1 → V => (1 : EulerFn χ hV).toFun (x 0)) = 1
    rw [χ.integral_const_indicator hD 1 (fun a => by simp only [one_toFun, mem_ofPred_eq]),
      EulerCharacteristic.chi_singleton₁, mul_one]
  map_mul' := integral_mul
  map_zero' := integral_zero χ
  map_add' f g := χ.integral_add f.integrable g.integrable

theorem totalIntegral_apply (f : EulerFn χ hV) :
    totalIntegral χ hV f = χ.integral fun x : Fin 1 → V => f.toFun (x 0) := rfl

/-- `ε(p_s) = 1`. -/
theorem totalIntegral_pt {s : V} (hs : s ∈ G) : totalIntegral χ hV (pt s hs) = 1 := by
  have hD : (Set.univ : Set V).Definable J {a : Fin 1 → V | a 0 = s} :=
    (Set.DefinableFun.proj J).ofPred_eq_const (Set.mem_univ s)
  rw [totalIntegral_apply, χ.integral_const_indicator hD 1
    (fun a => by simp only [pt_toFun, mem_ofPred_eq]), EulerCharacteristic.chi_singleton₁, mul_one]

/-- The characteristic function of the open interval `(s, u)`, for `s`, `u` in the base. -/
@[expose]
def ioo (s u : V) (hs : s ∈ G) (hu : u ∈ G) : EulerFn χ hV :=
  ⟨fun x => if x ∈ Set.Ioo s u then 1 else 0, isEulerFn_indicator
    ((hV.lt' le_rfl (J.definableFun_const _ hs) (Set.DefinableFun.proj J)).inter
      (hV.lt' le_rfl (Set.DefinableFun.proj J) (J.definableFun_const _ hu)) :
      (G : Set V).Definable J {x : Fin 1 → V | s < x 0 ∧ x 0 < u})⟩

theorem ioo_toFun {s u : V} (hs : s ∈ G) (hu : u ∈ G) (t : V) :
    (ioo s u hs hu : EulerFn χ hV).toFun t = if s < t ∧ t < u then 1 else 0 := by
  change (if t ∈ Set.Ioo s u then (1 : ℤ) else 0) = _
  simp

/-- `q_u - q_s = o + p_s` for `s < u`, where `q` is the lower ray and `o` the open interval
`(s, u)`. -/
theorem lowRay_sub_lowRay {s u : V} (hs : s ∈ G) (hu : u ∈ G) (hsu : s < u) :
    (lowRay u hu : EulerFn χ hV) - lowRay s hs = ioo s u hs hu + pt s hs := by
  ext t
  rw [sub_eq_add_neg, add_toFun, neg_toFun, add_toFun, lowRay_toFun, lowRay_toFun, ioo_toFun,
    pt_toFun]
  by_cases hts : t < s
  · rw [ite_pos_eq (hts.trans hsu), ite_pos_eq hts, ite_neg_eq (fun h => (lt_asymm hts h.1)),
      ite_neg_eq hts.ne]
    rfl
  · rw [ite_neg_eq hts]
    rcases (not_lt.mp hts).lt_or_eq with h | h
    · rw [ite_neg_eq (ne_of_gt h)]
      by_cases htu : t < u
      · rw [ite_pos_eq htu, ite_pos_eq ⟨h, htu⟩]
        rfl
      · rw [ite_neg_eq htu, ite_neg_eq (fun h' => htu h'.2)]
        rfl
    · rw [← h, ite_pos_eq hsu, ite_neg_eq (fun h' => lt_irrefl s h'.1), ite_pos_eq rfl]
      rfl

variable [IsOrderedAddMonoid V]

/-- `ε = χ(0, ∞)` on every lower ray. -/
theorem totalIntegral_lowRay {s : V} (hs : s ∈ G) :
    totalIntegral χ hV (lowRay s hs) = χ.rayValue := by
  rw [totalIntegral_apply, χ.integral_const_indicator
    (EulerCharacteristic.definable_lowerRay hV s) 1
    (fun a => by simp only [lowRay_toFun, mem_ofPred_eq]), one_mul, χ.chi_lowerRay hV]

/-- `ε = -1` on a bounded open interval. -/
theorem totalIntegral_ioo {s u : V} (hs : s ∈ G) (hu : u ∈ G) (hsu : s < u) :
    totalIntegral χ hV (ioo s u hs hu) = -1 := by
  rw [totalIntegral_apply, χ.integral_const_indicator
    ((EulerCharacteristic.definable_upperRay hV s).inter
      (EulerCharacteristic.definable_lowerRay hV u)) 1
    (fun a => by simp only [ioo_toFun, mem_ofPred_eq, mem_inter_iff]), one_mul]
  exact χ.chi_interval hV hsu

end EulerFn

end Total

/-! ### The polynomial of Euler integrals -/

section Poly

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  {JG : Language} [JG.Structure O.ValueGroupˣ] [Field F] [Module F (Additive O.ValueGroupˣ)]
  {Gm : Submodule F (Additive O.ValueGroupˣ)}

attribute [local instance] lambdaRingAdditiveStructure

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)
  (hV : OrderedValueData JG Gm.toAddSubgroup)

/-- **`B → ℤ[X]`, `(a, Σ f_k X^k) ↦ Σ ε(f_k) X^k`**: the identification of Notation 3.28. -/
@[expose]
def eulerPoly : lambdaTarget χ hV →+* ℤ[X] :=
  (Polynomial.mapRingHom (EulerFn.totalIntegral χ hV)).comp
    ((RingHom.snd _ _).comp (lambdaTarget χ hV).subtype)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem eulerPoly_apply (b : lambdaTarget χ hV) :
    eulerPoly χ hV b = b.val.2.map (EulerFn.totalIntegral χ hV) := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `f X^k ↦ ε(f) X^k`. -/
theorem eulerPoly_homogElt {k : ℕ} (hk : k ≠ 0) (f : EulerFn χ hV) :
    eulerPoly χ hV (homogElt k hk f) = monomial k (EulerFn.totalIntegral χ hV f) := by
  rw [eulerPoly_apply]
  exact Polynomial.map_monomial _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The part of degree `k` of `B` goes to `ℤ X^k`. -/
theorem eulerPoly_mem_homogPart {k : ℕ} {b : lambdaTarget χ hV} (hb : b ∈ homogPart χ hV k) :
    ∃ c : ℤ, eulerPoly χ hV b = monomial k c := by
  obtain ⟨f, hf, -⟩ := hb
  refine ⟨EulerFn.totalIntegral χ hV f, ?_⟩
  rw [eulerPoly_apply, hf]
  exact Polynomial.map_monomial _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `ε(p_{|γ|}) = 1` for the point `γ` of `ℤΓ`: the identification sends `p_γ - p₀` to `0`. -/
theorem totalIntegral_iotaHom_single (γ : baseSignedGroup F Gm) :
    EulerFn.totalIntegral χ hV (iotaHom χ hV (MonoidAlgebra.single γ 1)) = 1 := by
  rw [iotaHom_single]
  exact EulerFn.totalIntegral_pt _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `(p_γ - p₀) X^k ↦ 0`: the generators `p_γ - p₀` of the ideal `P` of Notation 3.28, in
positive degree. -/
theorem eulerPoly_pt_sub_one {k : ℕ} (hk : k ≠ 0) {s : Additive O.ValueGroupˣ}
    (hs : s ∈ Gm.toAddSubgroup) :
    eulerPoly χ hV (homogElt k hk (EulerFn.pt s hs - 1)) = 0 := by
  rw [eulerPoly_homogElt, map_sub, EulerFn.totalIntegral_pt, map_one, sub_self, map_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `(o + p₀) X^k ↦ 0` for the characteristic function `o` of a bounded open interval: the
generators `(o_γ + p₀) X` of the ideal `P` of Notation 3.28. -/
theorem eulerPoly_ioo_add_one {k : ℕ} (hk : k ≠ 0) {s u : Additive O.ValueGroupˣ}
    (hs : s ∈ Gm.toAddSubgroup) (hu : u ∈ Gm.toAddSubgroup) (hsu : s < u) :
    eulerPoly χ hV (homogElt k hk (EulerFn.ioo s u hs hu + 1)) = 0 := by
  rw [eulerPoly_homogElt, map_add, EulerFn.totalIntegral_ioo hs hu hsu, map_one, neg_add_cancel,
    map_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `p₀ X^k ↦ X^k`: the identification is onto `ℤ[X]`. -/
theorem eulerPoly_homogElt_one {k : ℕ} (hk : k ≠ 0) :
    eulerPoly χ hV (homogElt k hk 1) = X ^ k := by
  rw [eulerPoly_homogElt, map_one, Polynomial.X_pow_eq_monomial]

end Poly

end IntegrationTCVF.Section3
