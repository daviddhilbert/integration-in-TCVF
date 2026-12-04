module

public import TCVFSection3.SignedEuler
public import Section4.SignedValueGeneration
import all Section4.SignedValueGeneration

/-!
# §3.2 · The function `λ_I` of an object of `μΓ`

For an object `(I, μ)` of `μΓ[k]`, `μ_I(γ) = μ(γ) Π γ` (`tau`), and `λ_I : |Γ| → ℤ` sends `t` to
the Euler characteristic of `|μ_I|⁻¹(t)` (`lamFun`, summed over the tags of `I`). It has finitely
many values, each on a set definable over the base (`lamFun_isEulerFn`), so it lies in
`fn(|Γ|, ℤ)` (`lam`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section4.ValueObject
open FirstOrder FirstOrder.Language Set

variable {K F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

/-! ### Products in `Γ` -/

section Products

variable {JS : Language} [JS.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The relation `v_l = v_a Π_i v_{f(i)}` in `Γ` is definable. -/
theorem gdef_mul_prod : ∀ {I : Type} [Finite I] (n : ℕ) (f : Fin n → I) (a l : I),
    A.Definable JS {v : I → SignedValueGroup O | v l = v a * ∏ i, v (f i)}
  | I, _, 0, f, a, l => by
    convert gdef_eq (J := JS) (A := A) l a using 1
    ext v
    simp
  | I, _, n + 1, f, a, l => by
    have ih := gdef_mul_prod (I := I ⊕ Fin 1) n (fun i => .inl (f i.succ)) (.inr 0) (.inl l)
    have hm := gdef_mul hmul (I := I ⊕ Fin 1) (.inl a) (.inl (f 0)) (.inr 0)
    have h := (ih.inter hm).exists_of_finite
    convert h using 1
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ]
    constructor
    · intro hv
      refine ⟨fun _ => v a * v (f 0), ?_, rfl⟩
      rw [hv, mul_assoc]
    · rintro ⟨y, hy, hy0⟩
      rw [hy, hy0, mul_assoc]

end Products

/-! ### The weight function -/

section Weight

variable [Field F] {JS : Language} [JS.Structure (SignedValueGroup O)]
  {A : Set (SignedValueGroup O)}

/-- `μ_I(γ) = μ(γ) Π γ` on a piece of an object of `μΓ`. -/
@[expose]
def MuValueObject.tau {k : ℕ} (U : MuValueObject (J := JS) A k) (t : Fin U.tags)
    (x : U.piece t) : SignedValueGroup O :=
  U.form t x * ∏ i, x.val i

/-- The points of the piece `t` at which `|μ_I| = s`. -/
@[expose]
def MuValueObject.levelSet {k : ℕ} (U : MuValueObject (J := JS) A k) (t : Fin U.tags)
    (s : Additive O.ValueGroupˣ) : Set (Fin k → SignedValueGroup O) :=
  {x | ∃ h : x ∈ U.piece t, Additive.ofMul (U.tau t ⟨x, h⟩).2 = s}

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The graph of `μ_I` on a piece is definable. -/
theorem MuValueObject.definable_tauGraph {k : ℕ} (U : MuValueObject (J := JS) A k)
    (t : Fin U.tags) :
    A.Definable JS {v : Fin k ⊕ Fin 1 → SignedValueGroup O |
      ∃ x : U.piece t, x.val = v ∘ Sum.inl ∧ v (Sum.inr 0) = U.tau t x} := by
  have hσ := (formSet_sum_iff (U.form t)).mp (U.form_definable t)
  -- coordinates `(x, w)` and the value `r` of the volume form
  let I := (Fin k ⊕ Fin 1) ⊕ Fin 1
  have C1 := Set.Definable.preimage_comp
    (Sum.elim (fun i => (Sum.inl (Sum.inl i) : I)) fun _ => Sum.inr 0) hσ
  have C2 := gdef_mul_prod hmul (I := I) k (fun i => Sum.inl (Sum.inl i)) (Sum.inr 0)
    (Sum.inl (Sum.inr 0))
  have h := (C1.inter C2).exists_of_finite
  convert h using 1
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨fun _ => U.form t x, ⟨x, ?_, rfl⟩, ?_⟩
    · funext i
      exact congrFun hx i
    · change v (Sum.inr 0) = U.form t x * ∏ i, v (Sum.inl i)
      rw [hv]
      unfold MuValueObject.tau
      congr 1
      exact Finset.prod_congr rfl fun i _ => congrFun hx i
  · rintro ⟨r, ⟨x, hx, hr⟩, hv⟩
    have hx' : x.val = v ∘ Sum.inl := funext fun i => congrFun hx i
    refine ⟨x, hx', ?_⟩
    change v (Sum.inr 0) = r 0 * ∏ i, v (Sum.inl i) at hv
    change r 0 = U.form t x at hr
    rw [hv, hr]
    unfold MuValueObject.tau
    congr 1
    exact Finset.prod_congr rfl fun i _ => (congrFun hx' i).symm

end Weight


/-! ### The convolution formula -/

section Convolution

variable {V : Type*} [AddCommGroup V] [LinearOrder V] {J : Language} [J.Structure V]
  {G : AddSubgroup V} (hV : OrderedValueData J G) (χ : EulerCharacteristic V J)

omit [AddCommGroup V] [LinearOrder V] in
theorem definable_eulerFiber {I I' : Type} [Finite I] [Finite I'] {T : Set (I ⊕ I' → V)}
    (hT : (Set.univ : Set V).Definable J T) (a : I' → V) :
    (Set.univ : Set V).Definable J (eulerFiber T a) :=
  hT.preimage_map (F := fun x : I → V => Sum.elim x a) fun i => by
    cases i with
    | inl i => exact Set.DefinableFun.proj J
    | inr i => exact J.definableFun_const _ (Set.mem_univ _)

include hV in
/-- **The convolution formula for Euler characteristics.** If `T₁` is the graph of a function
`g₁` on its projection and `T₂` that of `g₂`, the Euler characteristic of `{g₁ + g₂ = s}` is
`∫ χ(g₁ = a) χ(g₂ = s - a) dχ(a)`. -/
theorem EulerCharacteristic.chi_convolution {I₁ I₂ : Type} [Finite I₁] [Finite I₂]
    {T₁ : Set (I₁ ⊕ Fin 1 → V)} {T₂ : Set (I₂ ⊕ Fin 1 → V)}
    (hT₁ : (Set.univ : Set V).Definable J T₁) (hT₂ : (Set.univ : Set V).Definable J T₂)
    (hfun : ∀ (y : I₁ → V) (a a' : Fin 1 → V), Sum.elim y a ∈ T₁ → Sum.elim y a' ∈ T₁ → a = a')
    (s : V) :
    χ.chi {y : I₁ ⊕ I₂ → V | ∃ a : Fin 1 → V, Sum.elim (y ∘ Sum.inl) a ∈ T₁ ∧
        Sum.elim (y ∘ Sum.inr) (fun _ => s - a 0) ∈ T₂} =
      χ.integral (fun a : Fin 1 → V =>
        χ.chi (eulerFiber T₁ a) * χ.chi (eulerFiber T₂ (fun _ => s - a 0))) := by
  classical
  let Z := {y : I₁ ⊕ I₂ → V | ∃ a : Fin 1 → V, Sum.elim (y ∘ Sum.inl) a ∈ T₁ ∧
    Sum.elim (y ∘ Sum.inr) (fun _ => s - a 0) ∈ T₂}
  let Z' := {w : (I₁ ⊕ I₂) ⊕ Fin 1 → V | Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) ∈ T₁ ∧
    Sum.elim (w ∘ Sum.inl ∘ Sum.inr) (fun _ => s - w (Sum.inr 0)) ∈ T₂}
  have hZ' : (Set.univ : Set V).Definable J Z' := by
    refine (hT₁.preimage_map (F := fun w : (I₁ ⊕ I₂) ⊕ Fin 1 → V =>
      Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) fun i => ?_).inter
      (hT₂.preimage_map (F := fun w : (I₁ ⊕ I₂) ⊕ Fin 1 → V =>
        Sum.elim (w ∘ Sum.inl ∘ Sum.inr) (fun _ => s - w (Sum.inr 0))) fun i => ?_)
    · cases i with
      | inl i => exact Set.DefinableFun.proj J
      | inr i => exact Set.DefinableFun.proj J
    · have hsub : (Set.univ : Set V).DefinableFun J (fun w : (I₁ ⊕ I₂) ⊕ Fin 1 → V =>
          s - w (Sum.inr 0)) :=
        hV.sub' (Set.subset_univ _) (J.definableFun_const _ (Set.mem_univ s))
          (Set.DefinableFun.proj J)
      cases i with
      | inl i => exact Set.DefinableFun.proj J
      | inr i => exact hsub
  -- `Z` and `Z'` are in bijection: the value `a` is determined by the point
  let R := {w : (I₁ ⊕ I₂) ⊕ ((I₁ ⊕ I₂) ⊕ Fin 1) → V |
    w ∘ Sum.inr ∈ Z' ∧ ∀ i, w (Sum.inr (Sum.inl i)) = w (Sum.inl i)}
  have hR : (Set.univ : Set V).Definable J R := by
    have h2 : (Set.univ : Set V).Definable J
        {w : (I₁ ⊕ I₂) ⊕ ((I₁ ⊕ I₂) ⊕ Fin 1) → V |
          ∀ i, w (Sum.inr (Sum.inl i)) = w (Sum.inl i)} := by
      rw [Set.ofPred_forall]
      exact Set.definable_iInter_of_finite fun i =>
        (Set.DefinableFun.proj J).ofPred_eq (Set.DefinableFun.proj J)
    exact (Set.Definable.preimage_comp Sum.inr hZ').inter h2
  have hRZ := χ.chi_eq_of_bijective_relation hR
    (fun y z z' h h' => by
      funext i
      cases i with
      | inl i => exact (h.2 i).trans (h'.2 i).symm
      | inr i =>
        have hz : z ∘ Sum.inl = y := funext h.2
        have hz' : z' ∘ Sum.inl = y := funext h'.2
        have h1 := h.1.1
        have h1' := h'.1.1
        change Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr) ∈ T₁ at h1
        change Sum.elim (z' ∘ Sum.inl ∘ Sum.inl) (z' ∘ Sum.inr) ∈ T₁ at h1'
        rw [← Function.comp_assoc, hz] at h1
        rw [← Function.comp_assoc, hz'] at h1'
        exact congrFun (hfun _ _ _ h1 h1') i)
    (fun y y' z h h' => funext fun i => (h.2 i).symm.trans (h'.2 i))
  have hP : {y : I₁ ⊕ I₂ → V | ∃ z, Sum.elim y z ∈ R} = Z := by
    ext y
    constructor
    · rintro ⟨z, hz1, hz2⟩
      have hz : z ∘ Sum.inl = y := funext hz2
      refine ⟨z ∘ Sum.inr, ?_, ?_⟩
      · have h := hz1.1
        change Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr) ∈ T₁ at h
        rwa [← Function.comp_assoc, hz] at h
      · have h := hz1.2
        change Sum.elim (z ∘ Sum.inl ∘ Sum.inr) (fun _ => s - z (Sum.inr 0)) ∈ T₂ at h
        rwa [← Function.comp_assoc, hz] at h
    · rintro ⟨a, ha1, ha2⟩
      exact ⟨Sum.elim y a, ⟨ha1, ha2⟩, fun i => rfl⟩
  have hQ : {z : (I₁ ⊕ I₂) ⊕ Fin 1 → V | ∃ y, Sum.elim y z ∈ R} = Z' := by
    ext z
    constructor
    · rintro ⟨y, hy, _⟩
      exact hy
    · intro hz
      exact ⟨z ∘ Sum.inl, hz, fun i => rfl⟩
  rw [hP, hQ] at hRZ
  change χ.chi Z = _
  rw [hRZ]
  -- integrate over `a`
  rw [← χ.integral_indicator hZ', χ.integral_sum_elim (IsConstructible.indicator hZ')]
  congr 1
  funext a
  have hfib : (fun x : I₁ ⊕ I₂ → V => if Sum.elim x a ∈ Z' then (1 : ℤ) else 0) =
      fun x => if x ∈ {y : I₁ ⊕ I₂ → V | y ∘ Sum.inl ∈ eulerFiber T₁ a ∧
        y ∘ Sum.inr ∈ eulerFiber T₂ (fun _ => s - a 0)} then 1 else 0 := by
    funext x
    rfl
  have hD : (Set.univ : Set V).Definable J {y : I₁ ⊕ I₂ → V | y ∘ Sum.inl ∈ eulerFiber T₁ a ∧
      y ∘ Sum.inr ∈ eulerFiber T₂ (fun _ => s - a 0)} :=
    (Set.Definable.preimage_comp Sum.inl (definable_eulerFiber hT₁ a)).inter
      (Set.Definable.preimage_comp Sum.inr (definable_eulerFiber hT₂ _))
  rw [hfib, χ.integral_indicator hD,
    χ.chi_prodSet (definable_eulerFiber hT₁ a) (definable_eulerFiber hT₂ _)]

end Convolution

/-! ### `λ_I` -/

section Lambda

variable [Field F] [LinearOrder F] [Module F (Additive O.ValueGroupˣ)]
  {JG JS : Language} [JG.Structure O.ValueGroupˣ] [JS.Structure (SignedValueGroup O)]
  {Gm : Submodule F (Additive O.ValueGroupˣ)} {A : Set (SignedValueGroup O)}

local instance lambdaAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance lambdaSignedStructure : JS.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (JS.Structure (SignedValueGroup O))

variable (interpret : SignedInterpretation (J := JG) (H := JS)
    (Gm : Set (Additive O.ValueGroupˣ)) A)

include interpret in
omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] in
/-- The strata of a set definable in `Γ` are definable over the base. -/
theorem definable_stratum {I : Type} [Fintype I] {D : Set (I → SignedValueGroup O)}
    (hD : A.Definable JS D) (b : I → SignTypeˣ) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG (stratum b D) :=
  (interpret D).mp hD b

include interpret in
omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] in
theorem strataDefinable_of_definable {I : Type} [Fintype I] {D : Set (I → SignedValueGroup O)}
    (hD : A.Definable JS D) : StrataDefinable (JG := JG) D :=
  fun b => ((interpret D).mp hD b).mono (Set.subset_univ _)

variable (hmul : A.Definable JS {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

/-- The family `{(y, s) : |μ_I(b, y)| = s}` of the strata of the level sets of `|μ_I|`. -/
@[expose]
def MuValueObject.levelFamily {k : ℕ} (U : MuValueObject (J := JS) A k) (t : Fin U.tags)
    (b : Fin k → SignTypeˣ) : Set (Fin k ⊕ Fin 1 → Additive O.ValueGroupˣ) :=
  {w | w ∘ Sum.inl ∈ stratum b (U.levelSet t (w (Sum.inr 0)))}

include interpret hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] in
theorem MuValueObject.definable_levelFamily {k : ℕ} (U : MuValueObject (J := JS) A k)
    (t : Fin U.tags) (b : Fin k → SignTypeˣ) :
    (Gm : Set (Additive O.ValueGroupˣ)).Definable JG (U.levelFamily t b) := by
  have hT := U.definable_tauGraph hmul t
  have h := Set.definable_finset_sup (L := JG) (A := (Gm : Set (Additive O.ValueGroupˣ)))
    (f := fun e : SignTypeˣ => stratum (Sum.elim b fun _ => e)
      {v : Fin k ⊕ Fin 1 → SignedValueGroup O |
        ∃ x : U.piece t, x.val = v ∘ Sum.inl ∧ v (Sum.inr 0) = U.tau t x})
    (fun e => definable_stratum (JG := JG) interpret hT _) Finset.univ
  rw [Finset.sup_set_eq_biUnion] at h
  convert h using 1
  ext w
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
  constructor
  · rintro ⟨hx, hs⟩
    refine ⟨(U.tau t ⟨_, hx⟩).1, ⟨_, hx⟩, ?_, ?_⟩
    · funext i
      rfl
    · change ((U.tau t ⟨_, hx⟩).1, (w (Sum.inr 0)).toMul) = U.tau t _
      rw [← hs]
      rfl
  · rintro ⟨e, x, hx, he⟩
    have hx' : x.val = fun i => ((b i, (w (Sum.inl i)).toMul) : SignedValueGroup O) :=
      funext fun i => congrFun hx i
    have hmem : (fun i => ((b i, ((w ∘ Sum.inl) i).toMul) : SignedValueGroup O)) ∈ U.piece t :=
      hx' ▸ x.property
    refine ⟨hmem, ?_⟩
    have hxe : x = ⟨_, hmem⟩ := Subtype.ext hx'
    rw [← hxe, ← he]
    rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem MuValueObject.stratum_levelSet {k : ℕ} (U : MuValueObject (J := JS) A k)
    (t : Fin U.tags) (b : Fin k → SignTypeˣ) (s : Fin 1 → Additive O.ValueGroupˣ) :
    stratum b (U.levelSet t (s 0)) = eulerFiber (U.levelFamily t b) s := by
  ext y
  change y ∈ stratum b (U.levelSet t (s 0)) ↔ y ∈ stratum b (U.levelSet t (Sum.elim y s (Sum.inr 0)))
  rfl

include interpret hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] in
theorem MuValueObject.strataDefinable_levelSet {k : ℕ} (U : MuValueObject (J := JS) A k)
    (t : Fin U.tags) (s : Additive O.ValueGroupˣ) :
    StrataDefinable (JG := JG) (U.levelSet t s) := by
  intro b
  have h := U.stratum_levelSet t b (fun _ => s)
  change stratum b (U.levelSet t s) = _ at h
  rw [h]
  have hF := (MuValueObject.definable_levelFamily (interpret := interpret) (hmul := hmul) (U := U) (t := t)
    (b := b)).mono (Set.subset_univ _)
  have := hF.preimage_map (F := fun y : Fin k → Additive O.ValueGroupˣ => Sum.elim y fun _ => s)
    (fun i => by
      cases i with
      | inl i => exact Set.DefinableFun.proj JG
      | inr i => exact JG.definableFun_const _ (Set.mem_univ s))
  exact this

variable (χ : EulerCharacteristic (Additive O.ValueGroupˣ) JG)

/-- §3.2: `λ_I(s) = χ(|μ_I|⁻¹(s))`, summed over the tags. -/
@[expose]
def MuValueObject.lamFun {k : ℕ} (U : MuValueObject (J := JS) A k)
    (s : Additive O.ValueGroupˣ) : ℤ :=
  ∑ t, signedChi χ (U.levelSet t s)

include interpret hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] in
/-- **`λ_I` lies in `fn(|Γ|, ℤ)`.** -/
theorem MuValueObject.lamFun_isEulerFn {k : ℕ} (U : MuValueObject (J := JS) A k) :
    IsEulerFn JG Gm.toAddSubgroup (U.lamFun χ) := by
  classical
  unfold IsEulerFn MuValueObject.lamFun signedChi
  have hfun : (fun x : Fin 1 → Additive O.ValueGroupˣ => ∑ t, ∑ b : Fin k → SignTypeˣ,
      χ.chi (stratum b (U.levelSet t (x 0)))) =
      fun x => ∑ t, ∑ b : Fin k → SignTypeˣ, χ.chi (eulerFiber (U.levelFamily t b) x) := by
    funext x
    simp only [MuValueObject.stratum_levelSet]
  rw [hfun]
  refine IsConstructible.finset_sum _ fun t _ => IsConstructible.finset_sum _ fun b _ => ?_
  have hF := MuValueObject.definable_levelFamily (interpret := interpret) (hmul := hmul) (U := U)
    (t := t) (b := b)
  exact ⟨χ.fiber_finite _ (hF.mono (Set.subset_univ _)), χ.fiber_definable _ _ hF⟩

/-! ### Invariance under isomorphisms -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem StrataDefinable.inter {I : Type} {D E : Set (I → SignedValueGroup O)}
    (hD : StrataDefinable (JG := JG) D) (hE : StrataDefinable (JG := JG) E) :
    StrataDefinable (JG := JG) (D ∩ E) := fun b => (hD b).inter (hE b)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem StrataDefinable.preimage_inl {I I' : Type} {L : Set (I → SignedValueGroup O)}
    (hL : StrataDefinable (JG := JG) L) :
    StrataDefinable (JG := JG) {w : I ⊕ I' → SignedValueGroup O | w ∘ Sum.inl ∈ L} := by
  intro b
  have h := Set.Definable.preimage_comp (Sum.inl : I → I ⊕ I') (hL (b ∘ Sum.inl))
  convert h using 1
  ext w
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- An isomorphism of `μΓ` preserves `|μ_I|` at every point. -/
theorem tau_snd_of_everywhere {k : ℕ} {x y : Fin k → SignedValueGroup O}
    {σ σ' : SignedValueGroup O}
    (h : σ.2 = σ'.2 * (valueJacobian O x y).2) :
    (σ * ∏ i, x i).2 = (σ' * ∏ i, y i).2 := by
  rw [Prod.snd_mul, Prod.snd_mul, h, Prod.snd_prod, Prod.snd_prod]
  unfold valueJacobian
  rw [Prod.snd_mul, Prod.snd_inv, Prod.snd_prod, Prod.snd_prod]
  simp only [mul_assoc]
  congr 1
  rw [mul_comm (∏ i, (y i).2), inv_mul_cancel_left]

omit [LinearOrder K] [IsStrictOrderedRing K] in
include interpret hmul in
/-- **`λ_I` depends only on the isomorphism class**: an isomorphism is cut into the slice
bijections, each of which maps the level sets of `|μ_I|` onto those of `|μ_J|`. -/
theorem MuValueObject.lamFun_iso {k : ℕ} {U W : MuValueObject (J := JS) A k}
    (Fh : MuValueObject.Hom F U W) : U.lamFun χ = W.lamFun χ := by
  classical
  funext s
  unfold MuValueObject.lamFun
  have hlevU (t : Fin U.tags) := U.strataDefinable_levelSet interpret hmul t s
  have hlevW (t' : Fin W.tags) := W.strataDefinable_levelSet interpret hmul t' s
  have hU (t : Fin U.tags) : signedChi χ (U.levelSet t s) =
      ∑ t' : Fin W.tags, signedChi χ (U.levelSet t s ∩ sliceSource Fh t t') := by
    have h : U.levelSet t s = ⋃ t' ∈ (Finset.univ : Finset (Fin W.tags)),
        (U.levelSet t s ∩ sliceSource Fh t t') := by
      ext x
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
      constructor
      · intro hx
        have hx' : x ∈ ⋃ t', sliceSource Fh t t' := (sliceSource_cover Fh t).symm ▸ hx.1
        obtain ⟨t', ht'⟩ := mem_iUnion.mp hx'
        exact ⟨t', hx, ht'⟩
      · rintro ⟨_, hx, _⟩
        exact hx
    have h2 := signedChi_biUnion χ Finset.univ (fun t' => U.levelSet t s ∩ sliceSource Fh t t')
      (fun t' _ => (hlevU t).inter
        (strataDefinable_of_definable interpret (sliceSource_definable Fh t t')))
      (fun t₁ _ t₂ _ hne =>
        (sliceSource_disjoint Fh t hne).mono inter_subset_right inter_subset_right)
    rw [← h] at h2
    exact h2
  have hW (t' : Fin W.tags) : signedChi χ (W.levelSet t' s) =
      ∑ t : Fin U.tags, signedChi χ (W.levelSet t' s ∩ sliceTarget Fh t t') := by
    have h : W.levelSet t' s = ⋃ t ∈ (Finset.univ : Finset (Fin U.tags)),
        (W.levelSet t' s ∩ sliceTarget Fh t t') := by
      ext y
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
      constructor
      · intro hy
        have hy' : y ∈ ⋃ t, sliceTarget Fh t t' := (sliceTarget_cover Fh t').symm ▸ hy.1
        obtain ⟨t, ht⟩ := mem_iUnion.mp hy'
        exact ⟨t, hy, ht⟩
      · rintro ⟨_, hy, _⟩
        exact hy
    have h2 := signedChi_biUnion χ Finset.univ (fun t => W.levelSet t' s ∩ sliceTarget Fh t t')
      (fun t _ => (hlevW t').inter
        (strataDefinable_of_definable interpret (sliceTarget_definable Fh t t')))
      (fun t₁ _ t₂ _ hne =>
        (sliceTarget_disjoint Fh t' hne).mono inter_subset_right inter_subset_right)
    rw [← h] at h2
    exact h2
  simp_rw [hU, hW]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => ?_
  -- the slice bijection restricted to a level set
  have hlev (x : sliceSource Fh t t') :
      Additive.ofMul (U.tau t ⟨x.val, x.property.1⟩).2 =
        Additive.ofMul (W.tau t' ⟨(sliceEquiv Fh t t' x).val,
          (sliceEquiv Fh t t' x).property.1⟩).2 := by
    congr 1
    exact tau_snd_of_everywhere (sliceEquiv_everywhere Fh t t' x)
  let D := U.levelSet t s ∩ sliceSource Fh t t'
  let E := W.levelSet t' s ∩ sliceTarget Fh t t'
  let e : D ≃ E :=
    { toFun := fun x => ⟨(sliceEquiv Fh t t' ⟨x.val, x.property.2⟩).val,
        ⟨⟨(sliceEquiv Fh t t' ⟨x.val, x.property.2⟩).property.1, by
          obtain ⟨_, hs⟩ := x.property.1
          rw [← hlev]
          exact hs⟩, (sliceEquiv Fh t t' ⟨x.val, x.property.2⟩).property⟩⟩
      invFun := fun y => ⟨((sliceEquiv Fh t t').symm ⟨y.val, y.property.2⟩).val,
        ⟨⟨((sliceEquiv Fh t t').symm ⟨y.val, y.property.2⟩).property.1, by
          obtain ⟨_, hs⟩ := y.property.1
          have h := hlev ((sliceEquiv Fh t t').symm ⟨y.val, y.property.2⟩)
          simp only [Equiv.apply_symm_apply] at h
          rw [h]
          exact hs⟩, ((sliceEquiv Fh t t').symm ⟨y.val, y.property.2⟩).property⟩⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  refine signedChi_iso χ e ?_
  have hG := strataDefinable_of_definable interpret (sliceEquiv_graph Fh t t')
  have hL := (hlevU t).preimage_inl (I' := Fin k)
  convert hG.inter hL using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨x, hx, hex⟩
    refine ⟨⟨⟨x.val, x.property.2⟩, hx, hex⟩, ?_⟩
    rw [← hx]
    exact x.property.1
  · rintro ⟨⟨x, hx, hex⟩, hl⟩
    refine ⟨⟨x.val, hx ▸ hl, x.property⟩, hx, ?_⟩
    exact hex

/-- `λ_I` as an element of `fn(|Γ|, ℤ)`. -/
@[expose]
def MuValueObject.lam (hV : OrderedValueData JG Gm.toAddSubgroup) {k : ℕ}
    (U : MuValueObject (J := JS) A k) : EulerFn χ hV :=
  ⟨U.lamFun χ, U.lamFun_isEulerFn interpret hmul χ⟩

/-! ### Products -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem MuValueObject.tau_prod {k l : ℕ} (U : MuValueObject (J := JS) A k)
    (W : MuValueObject (J := JS) A l) (T : Fin (U.prod hmul W).tags)
    (x : (U.prod hmul W).piece T) :
    (U.prod hmul W).tau T x =
      U.tau (finProdFinEquiv.symm T).1 ⟨x.val ∘ finSumFinEquiv ∘ Sum.inl, x.property.1⟩ *
        W.tau (finProdFinEquiv.symm T).2 ⟨x.val ∘ finSumFinEquiv ∘ Sum.inr, x.property.2⟩ := by
  unfold MuValueObject.tau
  change U.form _ _ * W.form _ _ * ∏ i, x.val i = _
  rw [Fin.prod_univ_add]
  simp only [Function.comp_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  exact mul_mul_mul_comm _ _ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem MuValueObject.tau_congr {k : ℕ} (U : MuValueObject (J := JS) A k) {t t' : Fin U.tags}
    (h : t = t') {x : U.piece t} {x' : U.piece t'} (hx : x.val = x'.val) :
    U.tau t x = U.tau t' x' := by
  subst h
  obtain ⟨x, hx1⟩ := x
  obtain ⟨x', hx2⟩ := x'
  change x = x' at hx
  subst hx
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem MuValueObject.mem_levelSet_prod {k l : ℕ} (U : MuValueObject (J := JS) A k)
    (W : MuValueObject (J := JS) A l) (t₁ : Fin U.tags) (t₂ : Fin W.tags)
    (s : Additive O.ValueGroupˣ) (w : Fin (k + l) → SignedValueGroup O) :
    w ∈ (U.prod hmul W).levelSet (finProdFinEquiv (t₁, t₂)) s ↔
      ∃ (h₁ : w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece t₁)
        (h₂ : w ∘ finSumFinEquiv ∘ Sum.inr ∈ W.piece t₂),
        Additive.ofMul (U.tau t₁ ⟨_, h₁⟩).2 + Additive.ofMul (W.tau t₂ ⟨_, h₂⟩).2 = s := by
  have hT : finProdFinEquiv.symm (finProdFinEquiv (t₁, t₂)) = (t₁, t₂) :=
    Equiv.symm_apply_apply _ _
  have hsplit (h : w ∈ (U.prod hmul W).piece (finProdFinEquiv (t₁, t₂)))
      (h₁ : w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece t₁)
      (h₂ : w ∘ finSumFinEquiv ∘ Sum.inr ∈ W.piece t₂) :
      Additive.ofMul ((U.prod hmul W).tau (finProdFinEquiv (t₁, t₂)) ⟨w, h⟩).2 =
        Additive.ofMul (U.tau t₁ ⟨_, h₁⟩).2 + Additive.ofMul (W.tau t₂ ⟨_, h₂⟩).2 := by
    have key := MuValueObject.tau_prod hmul U W (finProdFinEquiv (t₁, t₂)) ⟨w, h⟩
    rw [key, Prod.snd_mul, ofMul_mul,
      U.tau_congr (x' := ⟨w ∘ finSumFinEquiv ∘ Sum.inl, h₁⟩) (congrArg Prod.fst hT) rfl,
      W.tau_congr (x' := ⟨w ∘ finSumFinEquiv ∘ Sum.inr, h₂⟩) (congrArg Prod.snd hT) rfl]
  constructor
  · rintro ⟨h, hs⟩
    have h1 : w ∘ finSumFinEquiv ∘ Sum.inl ∈ U.piece t₁ := by
      have := h.1
      rw [hT] at this
      exact this
    have h2 : w ∘ finSumFinEquiv ∘ Sum.inr ∈ W.piece t₂ := by
      have := h.2
      rw [hT] at this
      exact this
    exact ⟨h1, h2, (hsplit h h1 h2).symm.trans hs⟩
  · rintro ⟨h1, h2, hs⟩
    have h : w ∈ (U.prod hmul W).piece (finProdFinEquiv (t₁, t₂)) := by
      refine ⟨?_, ?_⟩
      · rw [hT]
        exact h1
      · rw [hT]
        exact h2
    exact ⟨h, (hsplit h h1 h2).trans hs⟩

/-- A sign pattern on `Fin (k + l)` as a pair of sign patterns. -/
@[expose]
def signSplit (k l : ℕ) : (Fin (k + l) → SignTypeˣ) ≃ (Fin k → SignTypeˣ) × (Fin l → SignTypeˣ) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signSplit_symm_apply_left {k l : ℕ} (b₁ : Fin k → SignTypeˣ) (b₂ : Fin l → SignTypeˣ)
    (i : Fin k) : (signSplit k l).symm (b₁, b₂) (finSumFinEquiv (Sum.inl i)) = b₁ i := by
  simp [signSplit, Equiv.arrowCongr]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem signSplit_symm_apply_right {k l : ℕ} (b₁ : Fin k → SignTypeˣ) (b₂ : Fin l → SignTypeˣ)
    (i : Fin l) : (signSplit k l).symm (b₁, b₂) (finSumFinEquiv (Sum.inr i)) = b₂ i := by
  simp [signSplit, Equiv.arrowCongr]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem levelFamily_functional {k : ℕ} (U : MuValueObject (J := JS) A k) (t : Fin U.tags)
    (b : Fin k → SignTypeˣ) (y : Fin k → Additive O.ValueGroupˣ)
    (a a' : Fin 1 → Additive O.ValueGroupˣ)
    (ha : Sum.elim y a ∈ U.levelFamily t b) (ha' : Sum.elim y a' ∈ U.levelFamily t b) : a = a' := by
  funext i
  fin_cases i
  obtain ⟨h, hs⟩ := ha
  obtain ⟨h', hs'⟩ := ha'
  exact hs.symm.trans hs'

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem MuValueObject.stratum_levelSet' {k : ℕ} (U : MuValueObject (J := JS) A k)
    (t : Fin U.tags) (b : Fin k → SignTypeˣ) (s : Additive O.ValueGroupˣ) :
    stratum b (U.levelSet t s) = eulerFiber (U.levelFamily t b) (fun _ => s) := by
  ext y
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The stratum of a level set of a product, read in the coordinates of the two factors. -/
theorem MuValueObject.mem_stratum_levelSet_prod {k l : ℕ} (U : MuValueObject (J := JS) A k)
    (W : MuValueObject (J := JS) A l) (t₁ : Fin U.tags) (t₂ : Fin W.tags)
    (b₁ : Fin k → SignTypeˣ) (b₂ : Fin l → SignTypeˣ) (s : Additive O.ValueGroupˣ)
    (y : Fin k ⊕ Fin l → Additive O.ValueGroupˣ) :
    y ∘ finSumFinEquiv.symm ∈ stratum ((signSplit k l).symm (b₁, b₂))
        ((U.prod hmul W).levelSet (finProdFinEquiv (t₁, t₂)) s) ↔
      ∃ a : Fin 1 → Additive O.ValueGroupˣ, Sum.elim (y ∘ Sum.inl) a ∈ U.levelFamily t₁ b₁ ∧
        Sum.elim (y ∘ Sum.inr) (fun _ => s - a 0) ∈ W.levelFamily t₂ b₂ := by
  have e₁ : (fun i => (((signSplit k l).symm (b₁, b₂) i,
        ((y ∘ finSumFinEquiv.symm) i).toMul) : SignedValueGroup O)) ∘ finSumFinEquiv ∘ Sum.inl =
      fun i => ((b₁ i, ((y ∘ Sum.inl) i).toMul) : SignedValueGroup O) := by
    funext i
    simp only [Function.comp_apply, signSplit_symm_apply_left, Equiv.symm_apply_apply]
  have e₂ : (fun i => (((signSplit k l).symm (b₁, b₂) i,
        ((y ∘ finSumFinEquiv.symm) i).toMul) : SignedValueGroup O)) ∘ finSumFinEquiv ∘ Sum.inr =
      fun i => ((b₂ i, ((y ∘ Sum.inr) i).toMul) : SignedValueGroup O) := by
    funext i
    simp only [Function.comp_apply, signSplit_symm_apply_right, Equiv.symm_apply_apply]
  show (fun i => (((signSplit k l).symm (b₁, b₂) i, ((y ∘ finSumFinEquiv.symm) i).toMul) :
      SignedValueGroup O)) ∈ (U.prod hmul W).levelSet (finProdFinEquiv (t₁, t₂)) s ↔ _
  rw [MuValueObject.mem_levelSet_prod]
  constructor
  · rintro ⟨h₁, h₂, hs⟩
    have h₁' := e₁ ▸ h₁
    have h₂' := e₂ ▸ h₂
    refine ⟨fun _ => Additive.ofMul (U.tau t₁ ⟨_, h₁⟩).2, ⟨h₁', ?_⟩, ⟨h₂', ?_⟩⟩
    · change Additive.ofMul (U.tau t₁ ⟨_, h₁'⟩).2 = Additive.ofMul (U.tau t₁ ⟨_, h₁⟩).2
      rw [U.tau_congr (x' := ⟨_, h₁⟩) rfl e₁.symm]
    · change Additive.ofMul (W.tau t₂ ⟨_, h₂'⟩).2 = s - Additive.ofMul (U.tau t₁ ⟨_, h₁⟩).2
      rw [W.tau_congr (x' := ⟨_, h₂⟩) rfl e₂.symm, ← hs, add_sub_cancel_left]
  · rintro ⟨a, ⟨h₁, ha⟩, ⟨h₂, hb⟩⟩
    refine ⟨e₁ ▸ h₁, e₂ ▸ h₂, ?_⟩
    change Additive.ofMul (U.tau t₁ ⟨_, h₁⟩).2 = a 0 at ha
    change Additive.ofMul (W.tau t₂ ⟨_, h₂⟩).2 = s - a 0 at hb
    rw [U.tau_congr (x' := ⟨_, h₁⟩) rfl e₁, W.tau_congr (x' := ⟨_, h₂⟩) rfl e₂, ha, hb,
      add_sub_cancel]

include interpret hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] in
/-- **`λ_{I × J} = λ_I * λ_J`**, the convolution in `fn(|Γ|, ℤ)`. -/
theorem MuValueObject.lamFun_prod (hV : OrderedValueData JG Gm.toAddSubgroup) {k l : ℕ}
    (U : MuValueObject (J := JS) A k) (W : MuValueObject (J := JS) A l) :
    (U.prod hmul W).lamFun χ = EulerFn.conv χ (U.lamFun χ) (W.lamFun χ) := by
  classical
  funext s
  have hF₁ (t : Fin U.tags) (b : Fin k → SignTypeˣ) :=
    (U.definable_levelFamily interpret hmul t b).mono (Set.subset_univ _)
  have hF₂ (t : Fin W.tags) (b : Fin l → SignTypeˣ) :=
    (W.definable_levelFamily interpret hmul t b).mono (Set.subset_univ _)
  have hc₁ (t : Fin U.tags) (b : Fin k → SignTypeˣ) :
      IsConstructible JG (Set.univ : Set (Additive O.ValueGroupˣ))
        (fun a : Fin 1 → Additive O.ValueGroupˣ => χ.chi (eulerFiber (U.levelFamily t b) a)) :=
    ⟨χ.fiber_finite _ (hF₁ t b), χ.fiber_definable _ _ (hF₁ t b)⟩
  have hc₂ (t : Fin W.tags) (b : Fin l → SignTypeˣ) :
      IsConstructible JG (Set.univ : Set (Additive O.ValueGroupˣ))
        (fun a : Fin 1 → Additive O.ValueGroupˣ =>
          χ.chi (eulerFiber (W.levelFamily t b) (fun _ => s - a 0))) :=
    (IsConstructible.comp ⟨χ.fiber_finite _ (hF₂ t b), χ.fiber_definable _ _ (hF₂ t b)⟩
      (e := fun a : Fin 1 → Additive O.ValueGroupˣ => fun _ : Fin 1 => s - a 0) fun _ =>
        hV.sub' (Set.subset_univ _) (JG.definableFun_const _ (Set.mem_univ s))
          (Set.DefinableFun.proj JG))
  -- the right side, as a sum of convolutions of level sets
  have hrhs : EulerFn.conv χ (U.lamFun χ) (W.lamFun χ) s =
      ∑ t₁, ∑ t₂, ∑ b₁ : Fin k → SignTypeˣ, ∑ b₂ : Fin l → SignTypeˣ,
        χ.integral (fun a : Fin 1 → Additive O.ValueGroupˣ =>
          χ.chi (eulerFiber (U.levelFamily t₁ b₁) a) *
            χ.chi (eulerFiber (W.levelFamily t₂ b₂) (fun _ => s - a 0))) := by
    unfold EulerFn.conv
    have hfun : (fun a : Fin 1 → Additive O.ValueGroupˣ =>
        U.lamFun χ (a 0) * W.lamFun χ (s - a 0)) =
        fun a => ∑ t₁, ∑ t₂, ∑ b₁ : Fin k → SignTypeˣ, ∑ b₂ : Fin l → SignTypeˣ,
          χ.chi (eulerFiber (U.levelFamily t₁ b₁) a) *
            χ.chi (eulerFiber (W.levelFamily t₂ b₂) (fun _ => s - a 0)) := by
      funext a
      unfold MuValueObject.lamFun signedChi
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [MuValueObject.stratum_levelSet, MuValueObject.stratum_levelSet']
    rw [hfun]
    rw [χ.integral_finset_sum _ fun t₁ _ => IsConstructible.finset_sum _ fun t₂ _ =>
      IsConstructible.finset_sum _ fun b₁ _ => IsConstructible.finset_sum _ fun b₂ _ =>
        (hc₁ t₁ b₁).mul (hc₂ t₂ b₂)]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [χ.integral_finset_sum _ fun t₂ _ => IsConstructible.finset_sum _ fun b₁ _ =>
      IsConstructible.finset_sum _ fun b₂ _ => (hc₁ t₁ b₁).mul (hc₂ t₂ b₂)]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [χ.integral_finset_sum _ fun b₁ _ => IsConstructible.finset_sum _ fun b₂ _ =>
      (hc₁ t₁ b₁).mul (hc₂ t₂ b₂)]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    exact χ.integral_finset_sum _ fun b₂ _ => (hc₁ t₁ b₁).mul (hc₂ t₂ b₂)
  rw [hrhs]
  -- the left side, cut by the tags and the sign patterns of the two factors
  unfold MuValueObject.lamFun
  have htags : (∑ T : Fin (U.prod hmul W).tags, signedChi χ ((U.prod hmul W).levelSet T s)) =
      ∑ p : Fin U.tags × Fin W.tags,
        signedChi χ ((U.prod hmul W).levelSet (finProdFinEquiv p) s) :=
    (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
  rw [htags, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  unfold signedChi
  rw [← (signSplit k l).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  rw [← χ.chi_convolution hV (hF₁ t₁ b₁) (hF₂ t₂ b₂) (levelFamily_functional U t₁ b₁) s,
    ← χ.chi_reindex finSumFinEquiv
      ((U.prod hmul W).strataDefinable_levelSet interpret hmul (finProdFinEquiv (t₁, t₂)) s
        ((signSplit k l).symm (b₁, b₂)))]
  congr 1
  ext y
  exact MuValueObject.mem_stratum_levelSet_prod hmul U W t₁ t₂ b₁ b₂ s y

/-! ### Cuts, empty objects and the unit -/

include interpret hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder F] in
/-- A cut of the pieces cuts `λ_I`. -/
theorem MuValueObject.lamFun_cut {k : ℕ} (U : MuValueObject (J := JS) A k)
    (B C : Fin U.tags → Set (Fin k → SignedValueGroup O)) (hB : ∀ t, A.Definable JS (B t))
    (hC : ∀ t, A.Definable JS (C t)) (hBU : ∀ t, B t ⊆ U.piece t) (hCU : ∀ t, C t ⊆ U.piece t)
    (hdisj : ∀ t, Disjoint (B t) (C t)) (hcover : ∀ t, B t ∪ C t = U.piece t) :
    U.lamFun χ = fun s => (U.restrict B hB hBU).lamFun χ s + (U.restrict C hC hCU).lamFun χ s := by
  funext s
  unfold MuValueObject.lamFun
  trans ∑ t : Fin U.tags, (signedChi χ ((U.restrict B hB hBU).levelSet t s) +
    signedChi χ ((U.restrict C hC hCU).levelSet t s))
  swap
  · exact Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : U.levelSet t s = (U.restrict B hB hBU).levelSet t s ∪
      (U.restrict C hC hCU).levelSet t s := by
    ext x
    constructor
    · rintro ⟨h, hs⟩
      have h' : x ∈ B t ∪ C t := (hcover t).symm ▸ h
      rcases h' with hb | hc
      · exact Or.inl ⟨hb, hs⟩
      · exact Or.inr ⟨hc, hs⟩
    · rintro (⟨hb, hs⟩ | ⟨hc, hs⟩)
      · exact ⟨hBU t hb, hs⟩
      · exact ⟨hCU t hc, hs⟩
  rw [h, signedChi_union χ ((U.restrict B hB hBU).strataDefinable_levelSet interpret hmul t s)
    ((U.restrict C hC hCU).strataDefinable_levelSet interpret hmul t s)]
  rw [Set.disjoint_left]
  rintro x ⟨hb, _⟩ ⟨hc, _⟩
  exact Set.disjoint_left.mp (hdisj t) hb hc

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- An empty object has `λ_I = 0`. -/
theorem MuValueObject.lamFun_empty {k : ℕ} (U : MuValueObject (J := JS) A k)
    (h : IsEmpty U.data.points) : U.lamFun χ = fun _ => 0 := by
  funext s
  unfold MuValueObject.lamFun
  refine Finset.sum_eq_zero fun t _ => ?_
  have hempty : U.levelSet t s = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨hx, _⟩
    exact h.false ⟨t, x, hx⟩
  rw [hempty, signedChi_empty]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The unit has `λ_I = p_0`. -/
theorem MuValueObject.lamFun_unit (U : MuValueObject (J := JS) A 0) (t₀ : Fin U.tags)
    (x₀ : U.piece t₀) (huniq : ∀ (t : Fin U.tags) (_ : U.piece t), t = t₀)
    (h1 : U.form t₀ x₀ = 1) :
    U.lamFun χ = fun s => if s = 0 then 1 else 0 := by
  classical
  funext s
  unfold MuValueObject.lamFun
  have hτ : U.tau t₀ x₀ = 1 := by
    unfold MuValueObject.tau
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact h1
  refine (Fintype.sum_eq_single (f := fun t : Fin U.tags => signedChi χ (U.levelSet t s)) t₀
    ?_).trans ?_
  · intro t ht
    have hempty : U.levelSet t s = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨hx, _⟩
      exact ht (huniq t ⟨x, hx⟩)
    change signedChi χ (U.levelSet t s) = 0
    rw [hempty, signedChi_empty]
  · unfold signedChi
    rw [Fintype.sum_unique]
    have hpt (b : Fin 0 → SignTypeˣ) (y : Fin 0 → Additive O.ValueGroupˣ) :
        (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) = x₀.val := funext fun i => i.elim0
    by_cases hs : s = 0
    · rw [ite_pos_eq hs]
      have huniv (b : Fin 0 → SignTypeˣ) : stratum b (U.levelSet t₀ s) = Set.univ := by
        ext y
        simp only [mem_univ, iff_true]
        change (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) ∈ U.levelSet t₀ s
        rw [hpt b y]
        refine ⟨x₀.property, ?_⟩
        rw [hτ, hs]
        rfl
      rw [huniv, χ.chi_point]
    · rw [ite_neg_eq hs]
      have hempty (b : Fin 0 → SignTypeˣ) : stratum b (U.levelSet t₀ s) = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false]
        intro hy
        change (fun i => ((b i, (y i).toMul) : SignedValueGroup O)) ∈ U.levelSet t₀ s at hy
        rw [hpt b y] at hy
        obtain ⟨hx, hxs⟩ := hy
        apply hs
        rw [← hxs, hτ]
        rfl
      rw [hempty, χ.chi_empty]

end Lambda

end IntegrationTCVF.Section3
