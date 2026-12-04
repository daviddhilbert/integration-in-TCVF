module

public import TCVFSection3.ExchangeGamma
public import TCVFSection3.ProductHoms
import all Section4.Objects

/-!
# The semiring `K₊ μΓ^c[*]` is commutative

A finite set in `Γ^k` has `Γ`-dimension `0` when the value group is densely ordered and
nontrivial (`gammaDimLT_of_finite`): its coordinate projections have no interior. So for finite
objects of positive degree the signed identity of Definition 3.14 is required only outside the
whole object, and a reindexing that keeps the volume forms in `|Γ|` is an isomorphism whatever the
signs (`MuValueObject.isomorphic_of_perm_finite`). With the exchange rule this makes
`K₊ μΓ^c[*]` commutative (`cls_finite_mul_comm`, `finiteValueCommSemiring`), the base of the tensor
product of Proposition 3.19.
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}

/-! ### Finite sets have `Γ`-dimension `0` -/

section Topology

variable [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A nonempty open set of the value group is infinite. -/
theorem infinite_of_isOpen_value {s : Set O.ValueGroupˣ}
    (hs : @IsOpen _ (Preorder.topology _) s) (hne : s.Nonempty) : s.Infinite := by
  let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
  have _ : OrderTopology O.ValueGroupˣ := ⟨rfl⟩
  obtain ⟨γ, hγ⟩ := hne
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hγ))
  exact (Set.Ioo_infinite (ha.trans hb)).mono hsub

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A nonempty open set of `Γ^m`, `m ≥ 1`, is infinite. -/
theorem infinite_of_isOpen_gamma {m : ℕ} (hm : 1 ≤ m) {U : Set (Fin m → SignedValueGroup O)}
    (hU : @IsOpen _ (@Pi.topologicalSpace (Fin m) _ fun _ => gammaTopology O) U)
    (hne : U.Nonempty) : U.Infinite := by
  let _ : TopologicalSpace SignTypeˣ := ⊥
  let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
  obtain ⟨x, hx⟩ := hne
  let i : Fin m := ⟨0, hm⟩
  let φ : O.ValueGroupˣ → Fin m → SignedValueGroup O :=
    fun γ => Function.update x i ((x i).1, γ)
  have hφ : Continuous φ := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [φ, Function.update_self]
      exact continuous_const.prodMk continuous_id
    · simp only [φ, Function.update_of_ne hj]
      exact continuous_const
  have hφinj : Function.Injective φ := by
    intro γ γ' h
    have := congrFun h i
    simp only [φ, Function.update_self, Prod.mk.injEq] at this
    exact this.2
  have hpre : (φ ⁻¹' U).Infinite := by
    refine infinite_of_isOpen_value (hU.preimage hφ) ⟨(x i).2, ?_⟩
    change Function.update x i ((x i).1, (x i).2) ∈ U
    rw [show ((x i).1, (x i).2) = x i from rfl, Function.update_eq_self]
    exact hx
  exact (hpre.image hφinj.injOn).mono (Set.image_preimage_subset φ U)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A finite set in `Γ^n` has `Γ`-dimension less than every positive `k`. -/
theorem gammaDimLT_of_finite {n k : ℕ} {D : Set (Fin n → SignedValueGroup O)} (hD : D.Finite)
    (hk : 1 ≤ k) : GammaDimLT O D k := by
  let _ : TopologicalSpace SignTypeˣ := ⊥
  let _ : TopologicalSpace O.ValueGroupˣ := Preorder.topology _
  unfold GammaDimLT
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp [projectionDimensionWithBot]
  · rw [projectionDimensionWithBot, dimensionWithBot_of_nonempty hne]
    have h0 : projectionDimension D ≤ 0 := by
      rw [projectionDimension_le_iff]
      intro m p hm hi
      obtain ⟨y, hy⟩ := hi
      have hfin : (coordinateProjection p '' D).Finite := hD.image _
      exact (infinite_of_isOpen_gamma (m := m.val) hm isOpen_interior ⟨y, hy⟩).mono
        interior_subset hfin
    have : projectionDimension D = 0 := Nat.le_zero.mp h0
    rw [this]
    exact_mod_cast hk

end Topology

/-! ### Isomorphisms of finite objects -/

section Finite

variable {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  [Module 𝕂 (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂] in
/-- For finite objects of positive degree, a bijection of the tags with a permutation of the
coordinates that maps the pieces onto the pieces and keeps the volume forms in `|Γ|` is an
isomorphism of `μΓ[k]`: the signed identity is required only outside the whole object. -/
theorem MuValueObject.isomorphic_of_perm_finite {k : ℕ} (hk : 1 ≤ k)
    (U V : MuValueObject (J := J) A k) (hU : U.IsFinite) (τ : Fin U.tags ≃ Fin V.tags)
    (σ : Equiv.Perm (Fin k))
    (hmem : ∀ t (x : Fin k → SignedValueGroup O), x ∈ U.piece t ↔ x ∘ σ ∈ V.piece (τ t))
    (hform : ∀ t (x : U.piece t), (U.form t x).2 =
      (V.form (τ t) ⟨x.val ∘ σ, (hmem t x.val).mp x.property⟩).2) :
    U.Isomorphic 𝕂 V := by
  refine ⟨⟨U.permEquiv V τ σ hmem, U.definable_permEquiv V τ σ hmem, fun p => ?_, ⟨U.piece,
    U.isDefinable, fun t => gammaDimLT_of_finite (hU t) hk, fun p hp => (hp p.2.property).elim⟩⟩⟩
  · change (U.form p.1 p.2).2 = (V.form (τ p.1) ⟨p.2.val ∘ σ, _⟩).2 *
      (valueJacobian O p.2.val (p.2.val ∘ σ)).2
    rw [valueJacobian_perm, hform p.1 p.2, Prod.snd_one, mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
theorem MuValueObject.isFinite_iff {k : ℕ} (U : MuValueObject (J := J) A k) :
    U.IsFinite ↔ ∀ t, (U.piece t).Finite :=
  Iff.rfl

variable (hmul : A.Definable J {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
theorem MuValueObject.isFinite_prod {k l : ℕ} {U : MuValueObject (J := J) A k}
    {V : MuValueObject (J := J) A l} (hU : U.IsFinite) (hV : V.IsFinite) :
    (U.prod hmul V).IsFinite := by
  intro t
  let g : (Fin (k + l) → SignedValueGroup O) → (Fin k → SignedValueGroup O) × (Fin l → SignedValueGroup O) :=
    fun w => (w ∘ finSumFinEquiv ∘ Sum.inl, w ∘ finSumFinEquiv ∘ Sum.inr)
  have hg : Function.Injective g := by
    intro w w' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [← combine_split w, ← combine_split w']
    exact congrArg₂ combine h1 h2
  refine ((hU (finProdFinEquiv.symm t).1).prod (hV (finProdFinEquiv.symm t).2)).preimage
    hg.injOn |>.subset ?_
  intro w hw
  exact ⟨hw.1, hw.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
theorem MuValueObject.isFinite_point (c : SignedValueGroup O)
    (hc : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = c}) :
    (MuValueObject.point (J := J) (A := A) c hc).IsFinite := fun _ => Set.toFinite _

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
theorem MuValueObject.isFinite_relabel {m n : ℕ} {U : MuValueObject (J := J) A m}
    (hU : U.IsFinite) (e : Fin m ≃ Fin n) : (U.relabel e).IsFinite := by
  intro t
  have hinj : Function.Injective (fun w : Fin n → SignedValueGroup O => w ∘ e) := by
    intro w w' h
    funext i
    have := congrFun h (e.symm i)
    simpa using this
  exact (hU t).preimage hinj.injOn

/-! ### Classes in `K₊ μΓ^c[*]` -/

/-- The class of a finite object in `K₊ μΓ^c[*]`. -/
abbrev fcls {k : ℕ} (U : MuValueObject (J := J) A k) (hU : U.IsFinite) :
    (muGammaFinite (J := J) A 𝕂).Semiring :=
  (muGammaFinite (J := J) A 𝕂).cls ⟨U, hU⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem fcls_prod {k l : ℕ} (U : MuValueObject (J := J) A k) (V : MuValueObject (J := J) A l)
    (hU : U.IsFinite) (hV : V.IsFinite) :
    fcls 𝕂 U hU * fcls 𝕂 V hV = fcls 𝕂 (U.prod hmul V) (MuValueObject.isFinite_prod hmul hU hV) :=
  (GradedScissors.cls_eq_mul (C := muGammaFinite (J := J) A 𝕂) (U := ⟨U, hU⟩) (V := ⟨V, hV⟩)
    (W := ⟨U.prod hmul V, MuValueObject.isFinite_prod hmul hU hV⟩)
    (MuValueObject.isomorphic_refl 𝕂 (U.prod hmul V))).symm

omit [LinearOrder K] [IsStrictOrderedRing K] [DenselyOrdered O.ValueGroupˣ]
  [Nontrivial O.ValueGroupˣ] in
theorem fcls_relabel_cast {m n : ℕ} (h : m = n) (U : MuValueObject (J := J) A m)
    (hU : U.IsFinite) :
    fcls 𝕂 (U.relabel (finCongr h)) (MuValueObject.isFinite_relabel hU _) = fcls 𝕂 U hU := by
  subst h
  apply GradedScissors.cls_eq_of_iso (C := muGammaFinite (J := J) A 𝕂)
  refine MuValueObject.isomorphic_of_perm 𝕂 _ _ (Equiv.refl _) 1 (fun t x => ?_) (fun t x => ?_)
  · change x ∘ finCongr rfl ∈ U.piece t ↔ x ∈ U.piece t
    rw [finCongr_refl]
    rfl
  · rw [Equiv.Perm.sign_one, map_one, mul_one]
    exact U.form_congr rfl (funext fun _ => rfl) _ _

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing 𝕂]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ] in
theorem fcls_point_one (h1 : A.Definable J {v : Fin 1 → SignedValueGroup O | v 0 = 1}) :
    fcls 𝕂 (MuValueObject.point (J := J) (A := A) 1 h1) (MuValueObject.isFinite_point 1 h1) =
      1 :=
  GradedScissors.cls_eq_one (C := muGammaFinite (J := J) A 𝕂)
    ⟨⟨(0 : Fin 1), ⟨Fin.elim0, mem_univ _⟩⟩, fun _ => Sigma.subtype_ext
      (Subsingleton.elim (α := Fin 1) _ _)
      (funext fun i => i.elim0), rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A point with a volume form of sign `±1` is absorbed by a finite object of positive degree,
and the point with the volume form `1` by every finite object. -/
theorem fcls_prod_signPoint {n : ℕ} (W : MuValueObject (J := J) A n) (hW : W.IsFinite)
    (s : ℤˣ) (hs : n = 0 → s = 1) :
    fcls 𝕂 (W.prod hmul (signPointGamma hmul s))
      (MuValueObject.isFinite_prod hmul hW (MuValueObject.isFinite_point _ _)) = fcls 𝕂 W hW := by
  by_cases hn : n = 0
  · obtain rfl := hs hn
    rw [← fcls_prod 𝕂 hmul W _ hW (MuValueObject.isFinite_point _ _)]
    have h1 : signElement O (1 : ℤˣ) = 1 := map_one _
    have hp : fcls 𝕂 (signPointGamma (J := J) (A := A) hmul 1) (MuValueObject.isFinite_point _ _) =
        fcls 𝕂 (MuValueObject.point (J := J) (A := A) 1 (gdef_one hmul))
          (MuValueObject.isFinite_point _ _) := by
      unfold signPointGamma
      congr 2
    rw [hp, fcls_point_one, mul_one]
  · have hk : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [← fcls_relabel_cast 𝕂 (Nat.add_zero n)]
    apply GradedScissors.cls_eq_of_iso (C := muGammaFinite (J := J) A 𝕂)
    let τ : Fin ((W.prod hmul (signPointGamma hmul s)).relabel
        (finCongr (Nat.add_zero n))).tags ≃ Fin W.tags := finCongr (Nat.mul_one _)
    have htag (t : Fin ((W.prod hmul (signPointGamma hmul s)).relabel
        (finCongr (Nat.add_zero n))).tags) : (finProdFinEquiv.symm t).1 = τ t :=
      Fin.ext (finProdFinEquiv_symm_mul_one_fst (n := W.tags) t)
    have hcoord (x : Fin n → SignedValueGroup O) :
        (x ∘ finCongr (Nat.add_zero n)) ∘ finSumFinEquiv ∘ Sum.inl = x := by
      funext i
      simp only [Function.comp_apply]
      congr 1
    refine MuValueObject.isomorphic_of_perm_finite 𝕂 hk _ _
      (MuValueObject.isFinite_relabel (MuValueObject.isFinite_prod hmul hW
        (MuValueObject.isFinite_point _ _)) _) τ 1 (fun t x => ?_) (fun t x => ?_)
    · change (x ∘ finCongr (Nat.add_zero n)) ∘ finSumFinEquiv ∘ Sum.inl ∈
          W.piece (finProdFinEquiv.symm t).1 ∧
        (x ∘ finCongr (Nat.add_zero n)) ∘ finSumFinEquiv ∘ Sum.inr ∈ univ ↔
          x ∘ ⇑(1 : Equiv.Perm (Fin n)) ∈ W.piece (τ t)
      rw [hcoord, htag]
      exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
    · obtain ⟨y, hy⟩ := x
      change (W.form _ ⟨(y ∘ finCongr (Nat.add_zero n)) ∘ finSumFinEquiv ∘ Sum.inl, _⟩ *
        signElement O s).2 = (W.form (τ t) ⟨y ∘ ⇑(1 : Equiv.Perm (Fin n)), _⟩).2
      rw [Prod.snd_mul, signElement_snd, mul_one]
      exact congrArg Prod.snd (W.form_congr (htag t) (hcoord y) _ _)

include hmul in
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **`K₊ μΓ^c[*]` is commutative** on classes: the exchange rule, and `[-1]` is absorbed in
positive degree. -/
theorem fcls_mul_comm {k l : ℕ} (U : MuValueObject (J := J) A k) (V : MuValueObject (J := J) A l)
    (hU : U.IsFinite) (hV : V.IsFinite) :
    fcls 𝕂 U hU * fcls 𝕂 V hV = fcls 𝕂 V hV * fcls 𝕂 U hU := by
  rw [fcls_prod 𝕂 hmul U V hU hV, fcls_prod 𝕂 hmul V U hV hU]
  have hfin : (((V.prod hmul U).prod hmul (signPointGamma hmul ((-1) ^ (k * l)))).relabel
      (finCongr (by omega : l + k + 0 = k + l))).IsFinite :=
    MuValueObject.isFinite_relabel (MuValueObject.isFinite_prod hmul
      (MuValueObject.isFinite_prod hmul hV hU) (MuValueObject.isFinite_point _ _)) _
  have e : fcls 𝕂 (U.prod hmul V) (MuValueObject.isFinite_prod hmul hU hV) =
      fcls 𝕂 _ hfin :=
    GradedScissors.cls_eq_of_iso (C := muGammaFinite (J := J) A 𝕂)
      (exchange_isomorphic_gamma 𝕂 hmul U V)
  rw [e, fcls_relabel_cast 𝕂 _ _ (MuValueObject.isFinite_prod hmul
    (MuValueObject.isFinite_prod hmul hV hU) (MuValueObject.isFinite_point _ _)),
    fcls_prod_signPoint 𝕂 hmul _ (MuValueObject.isFinite_prod hmul hV hU)]
  intro h0
  have hk : k = 0 := by omega
  rw [hk, Nat.zero_mul, pow_zero]

end Finite

/-! ### Commutativity of a presented semiring -/

namespace GradedScissors

universe u

/-- A presented Grothendieck semiring whose classes commute is commutative. -/
theorem semiring_mul_comm (C : GradedScissors.{u})
    (h : ∀ {k l : ℕ} (U : C.Obj k) (V : C.Obj l), C.cls U * C.cls V = C.cls V * C.cls U)
    (x y : C.Semiring) : x * y = y * x := by
  have key (a : FreeAlgebra ℕ C.Generator) {k : ℕ} (V : C.Obj k) :
      Commute ((ringConGen (C.Rel ℕ)).mk' a) (C.cls V) := by
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ C.Generator)) r, map_natCast]
      exact Nat.cast_commute r _
    | grade1 g => exact h g.2 V
    | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_left hb
    | add a b ha hb =>
      rw [map_add]
      exact ha.add_left hb
  obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℕ)) x
  obtain ⟨b, rfl⟩ := RingCon.mk'_surjective (c := ringConGen (C.Rel ℕ)) y
  suffices Commute ((ringConGen (C.Rel ℕ)).mk' a) ((ringConGen (C.Rel ℕ)).mk' b) from this.eq
  induction b using FreeAlgebra.induction with
  | grade0 r =>
    rw [eq_natCast (algebraMap ℕ (FreeAlgebra ℕ C.Generator)) r, map_natCast]
    exact (Nat.cast_commute r _).symm
  | grade1 g => exact key a g.2
  | mul b c hb hc =>
    rw [map_mul]
    exact hb.mul_right hc
  | add b c hb hc =>
    rw [map_add]
    exact hb.add_right hc

end GradedScissors

section CommSemiring

variable {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂]
  [Module 𝕂 (Additive O.ValueGroupˣ)]
  [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
  (hmul : A.Definable J {v : Fin 3 → SignedValueGroup O | v 2 = v 0 * v 1})

/-- `K₊ μΓ^c[*]` as a commutative semiring. -/
@[expose, instance_reducible]
def finiteValueCommSemiring : CommSemiring (muGammaFinite (J := J) A 𝕂).Semiring :=
  { (inferInstance : Semiring (muGammaFinite (J := J) A 𝕂).Semiring) with
    mul_comm := GradedScissors.semiring_mul_comm _ fun U V => fcls_mul_comm 𝕂 hmul U.1 V.1 U.2 V.2 }

end CommSemiring

end IntegrationTCVF.Section3
