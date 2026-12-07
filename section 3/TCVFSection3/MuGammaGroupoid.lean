module

public import TCVFSection3.ValueTameness
public import TCVFSection3.GammaSlices
public import TCVFSection3.ValueGroupoids
import all Section4.SignedValueGeneration

/-!
# Remark 3.5 for `μΓ[k]` and `μΓ^c[k]` · The groupoids

The morphisms of `μΓ[k]` (Definition 3.14, `MuValueObject.Hom`) are bijections defined at every
point, and all their fields but the bijection are propositions. So no quotient is needed: the
category laws are the laws of bijections, and the content of Remark 3.5 for `μΓ[k]` is that
identities, composites and inverses of morphisms are morphisms.

* **Identities** (`MuValueObject.Hom.refl`): the identity has linear part `1` everywhere and
  `Γ`-Jacobian `1`; the exceptional set is empty.
* **Composites** (`MuValueObject.Hom.trans`): the linear part of `G ∘ F` is `E D` by the chain
  rule, off the exceptional set of `F` and the preimage under `F` of that of `G`; the preimage is
  small since images of small definable sets under definable bijections are small.
* **Inverses** (`MuValueObject.Hom.symm`): the linear part of `F⁻¹` at `F p` is `D⁻¹` when `p` is an
  interior point of its piece; the exceptional set is the image under `F` of the exceptional set
  of `F` and of the non-interior points of the pieces, which is small.

The facts about small sets used here are bundled as `MuGammaInputs`; they follow from the
semilinearity of the sets definable in `|Γ|` and from Lemma 2.29 (`MuGammaInputs.of_semilinear`).
With them, `μΓ[k]` is a groupoid (`MuGammaCat`, `MuGammaCat.instGroupoid`), whose isomorphisms are
those of Definition 3.14 (`MuGammaCat.nonempty_iso_iff`), and so is its full subcategory `μΓ^c[k]`
of the finite objects (`MuGammaCatFinite`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 GeneralizedEuler.Section4.Polyhedral
open ValueObject FirstOrder Set CategoryTheory

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {J : Language} [J.Structure (SignedValueGroup O)] (A : Set (SignedValueGroup O))
  (𝕂 : Type*) [Field 𝕂] [LinearOrder 𝕂] [Module 𝕂 (Additive O.ValueGroupˣ)]

/-- The interior in `Γ^k`, for the topology of `Γ`. -/
local notation "intΓ" => @interior _ (@Pi.topologicalSpace _ _ fun _ => gammaTopology O)

/-- **The facts about small definable sets in `Γ^k`** used by the morphisms of `μΓ[k]`: the order
of `|Γ|` is compatible with the field of exponents; finite unions of small definable sets are
small; the points of a definable set not interior to it lie in a small definable set; and images
of small definable sets under definable bijections are small. -/
structure MuGammaInputs : Prop where
  ordered : IsStrictOrderedModule 𝕂 (Additive O.ValueGroupˣ)
  union : ∀ {k : ℕ} {X Y : Set (Fin k → SignedValueGroup O)}, A.Definable J X → A.Definable J Y →
    GammaDimLT O X k → GammaDimLT O Y k → GammaDimLT O (X ∪ Y) k
  iUnion : ∀ {k n : ℕ} {X : Fin n → Set (Fin k → SignedValueGroup O)},
    (∀ i, A.Definable J (X i)) → (∀ i, GammaDimLT O (X i) k) → GammaDimLT O (⋃ i, X i) k
  boundary : ∀ {k : ℕ} {Y : Set (Fin k → SignedValueGroup O)}, A.Definable J Y →
    ∃ B : Set (Fin k → SignedValueGroup O), A.Definable J B ∧ GammaDimLT O B k ∧
      Y ⊆ intΓ Y ∪ B
  image : ∀ {k : ℕ} {D C : Set (Fin k → SignedValueGroup O)}, A.Definable J D →
    A.Definable J C → ∀ e : D ≃ C, A.Definable J {w : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ x : D, x.val = w ∘ Sum.inl ∧ (e x).val = w ∘ Sum.inr} →
    ∀ {X : Set (Fin k → SignedValueGroup O)}, A.Definable J X → GammaDimLT O X k →
      GammaDimLT O (imageSet e X) k

section OfSemilinear

variable {A 𝕂} [IsStrictOrderedRing 𝕂] {JG : Language} [JG.Structure O.ValueGroupˣ]
  {G : Submodule 𝕂 (Additive O.ValueGroupˣ)}

local instance muGammaAdditiveStructure : JG.Structure (Additive O.ValueGroupˣ) :=
  inferInstanceAs (JG.Structure O.ValueGroupˣ)

local instance muGammaSignedStructure : J.Structure (SignTypeˣ × Additive O.ValueGroupˣ) :=
  inferInstanceAs (J.Structure (SignedValueGroup O))

/-- **The inputs hold** when `|Γ|` is a densely and strictly ordered `𝕂`-vector space, the sets
definable in `|Γ|` are semilinear, and definable bijections are piecewise affine (Lemma 2.29). -/
theorem MuGammaInputs.of_semilinear [IsStrictOrderedModule 𝕂 (Additive O.ValueGroupˣ)]
    [DenselyOrdered O.ValueGroupˣ] [Nontrivial O.ValueGroupˣ]
    (interpret : SignedInterpretation (J := JG) (H := J) (G : Set (Additive O.ValueGroupˣ)) A)
    (lang : ValueLanguage (J := JG) G)
    (semi : ∀ {k} (D : Set (Fin k → Additive O.ValueGroupˣ)),
      (G : Set (Additive O.ValueGroupˣ)).Definable JG D → SemilinearOver G D)
    (affine : HasSignedAffinePartitions (JG := JG) (JS := J) G A) :
    MuGammaInputs (J := J) A 𝕂 where
  ordered := inferInstance
  union hX hY hXs hYs := GammaDimLT.union interpret lang semi hX hY hXs hYs
  iUnion hX hXs := gammaDimLT_iUnion interpret lang semi hX hXs
  boundary hY := exists_small_boundary interpret lang semi hY
  image hD hC e he _ hX hXs := GammaDimLT.imageSet interpret lang semi affine hD hC e he hX hXs

end OfSemilinear

variable {A 𝕂}

/-! ### Slices -/

section Slices

variable {k : ℕ} {U V : MuValueObject (J := J) A k} (F : MuValueObject.Hom 𝕂 U V)

/-- The graph of the inverse of a slice bijection is definable. -/
theorem sliceEquiv_symm_graph (t : Fin U.tags) (t' : Fin V.tags) :
    A.Definable J {w : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ y : sliceTarget F t t', y.val = w ∘ Sum.inl ∧
        ((sliceEquiv F t t').symm y).val = w ∘ Sum.inr} := by
  convert (sliceEquiv_graph F t t').preimage_comp (Sum.swap : Fin k ⊕ Fin k → Fin k ⊕ Fin k)
    using 1
  ext w
  constructor
  · rintro ⟨y, hy, hx⟩
    refine ⟨(sliceEquiv F t t').symm y, ?_, ?_⟩
    · rw [hx]
      rfl
    · rw [Equiv.apply_symm_apply, hy]
      rfl
  · rintro ⟨x, hx, hy⟩
    refine ⟨sliceEquiv F t t' x, ?_, ?_⟩
    · rw [hy]
      rfl
    · rw [Equiv.symm_apply_apply, hx]
      rfl

/-- A point of the piece `I_t` lies in the source slice of the tag of its image. -/
theorem mem_sliceSource_of_apply (t : Fin U.tags) (α : Fin k → SignedValueGroup O)
    (hα : α ∈ U.piece t) :
    α ∈ sliceSource F t (F.toEquiv ⟨t, α, hα⟩).1 :=
  ⟨hα, (F.toEquiv ⟨t, α, hα⟩).2.val, (F.toEquiv ⟨t, α, hα⟩).2.property, rfl⟩

end Slices

/-! ### Identities, composites and inverses -/

section Closure

variable [IsStrictOrderedRing 𝕂] {k : ℕ}

/-- **The identity** of an object of `μΓ[k]` is a morphism: its linear part is `1` and its
`Γ`-Jacobian is `1` at every point. -/
@[expose]
def MuValueObject.Hom.refl (U : MuValueObject (J := J) A k) : MuValueObject.Hom 𝕂 U U where
  toEquiv := Equiv.refl _
  definable := ValueCat.definable_refl U.toValueObject
  everywhere p := by
    change (U.data.formAt p).2 = (U.data.formAt p).2 * (valueJacobian O p.2.val p.2.val).2
    rw [valueJacobian_self]
    exact (mul_one _).symm
  generic := ⟨fun _ => ∅, fun _ => Set.definable_empty, fun _ => gammaDimLT_empty k,
    fun p _ => ⟨1, 1, hasLinearPartAt_id p, by rw [Matrix.det_one, sign_one]; rfl, by
      change U.data.formAt p = U.data.formAt p * valueJacobian O p.2.val p.2.val * (1, 1)
      rw [valueJacobian_self, mul_one]
      exact (mul_one _).symm⟩⟩

/-- `(s, 1)⁻¹ = (s, 1)` in `Γ`. -/
theorem signPair_inv (s : SignTypeˣ) :
    ((s, (1 : O.ValueGroupˣ)) : SignedValueGroup O)⁻¹ = (s, 1) := by
  refine Prod.ext ?_ (inv_one)
  change s⁻¹ = s
  rcases signUnit_cases s with rfl | rfl <;> rfl

variable (h : MuGammaInputs (J := J) A 𝕂)
include h

/-- **The composite** of two morphisms of `μΓ[k]` is a morphism: off the exceptional set of `F`
and the preimage under `F` of that of `G`, the linear part of `G ∘ F` is the product of the
linear parts, and the signs and the volume forms multiply. -/
@[expose]
def MuValueObject.Hom.trans {U V W : MuValueObject (J := J) A k}
    (F : MuValueObject.Hom 𝕂 U V) (G : MuValueObject.Hom 𝕂 V W) : MuValueObject.Hom 𝕂 U W where
  toEquiv := F.toEquiv.trans G.toEquiv
  definable := ValueCat.definable_trans F.toEquiv G.toEquiv F.definable G.definable
  everywhere := everywhere_trans F.toEquiv G.toEquiv F.everywhere G.everywhere
  generic := by
    have := h.ordered
    obtain ⟨NF, hNFd, hNFs, hNF⟩ := F.generic
    obtain ⟨NG, hNGd, hNGs, hNG⟩ := G.generic
    let pre (t : Fin U.tags) (t' : Fin V.tags) : Set (Fin k → SignedValueGroup O) :=
      imageSet (sliceEquiv F t t').symm (NG t' ∩ sliceTarget F t t')
    have hpred (t : Fin U.tags) (t' : Fin V.tags) : A.Definable J (pre t t') :=
      imageSet_definable _ (sliceEquiv_symm_graph F t t')
        ((hNGd t').inter (sliceTarget_definable F t t'))
    have hpres (t : Fin U.tags) (t' : Fin V.tags) : GammaDimLT O (pre t t') k :=
      h.image (sliceTarget_definable F t t') (sliceSource_definable F t t') _
        (sliceEquiv_symm_graph F t t') ((hNGd t').inter (sliceTarget_definable F t t'))
        ((hNGs t').mono inter_subset_left)
    refine ⟨fun t => NF t ∪ ⋃ t', pre t t', fun t => (hNFd t).union
      (definable_iUnion_of_finite fun t' => hpred t t'), fun t => h.union (hNFd t)
      (definable_iUnion_of_finite fun t' => hpred t t') (hNFs t) (h.iUnion (hpred t) (hpres t)),
      fun p hp => ?_⟩
    have hpF : p.2.val ∉ NF p.1 := fun hh => hp (Or.inl hh)
    obtain ⟨D, s, hD, hs, hform⟩ := hNF p hpF
    have hq : (F.toEquiv p).2.val ∉ NG (F.toEquiv p).1 := by
      intro hh
      apply hp
      right
      refine mem_iUnion.mpr ⟨(F.toEquiv p).1, ?_⟩
      obtain ⟨t, α, hα⟩ := p
      let x : sliceSource F t (F.toEquiv ⟨t, α, hα⟩).1 := ⟨α, mem_sliceSource_of_apply F t α hα⟩
      refine ⟨sliceEquiv F t _ x, ⟨?_, (sliceEquiv F t _ x).property⟩, ?_⟩
      · change (F.toEquiv ⟨t, α, _⟩).2.val ∈ _
        exact hh
      · rw [Equiv.symm_apply_apply]
    obtain ⟨E, s', hE, hs', hform'⟩ := hNG (F.toEquiv p) hq
    refine ⟨E * D, s' * s, HasLinearPartAt.comp (F := ⇑F.toEquiv) (G := ⇑G.toEquiv) hD hE,
      sign_det_mul hs hs', ?_⟩
    change U.data.formAt p = W.data.formAt (G.toEquiv (F.toEquiv p)) *
      valueJacobian O p.2.val (G.toEquiv (F.toEquiv p)).2.val * ((s' * s : SignTypeˣ), 1)
    rw [hform, hform', ← valueJacobian_mul_valueJacobian p.2.val (F.toEquiv p).2.val
      (G.toEquiv (F.toEquiv p)).2.val]
    have hsign : (((s' * s : SignTypeˣ), (1 : O.ValueGroupˣ)) : SignedValueGroup O) =
        (s', 1) * (s, 1) := by
      rw [Prod.mk_mul_mk, mul_one]
    rw [hsign]
    ac_rfl

/-- **The inverse** of a morphism of `μΓ[k]` is a morphism: at the image of a point interior to
its piece and outside the exceptional set of `F`, the linear part of `F⁻¹` is the inverse of that
of `F`; the remaining points are the image of a small definable set. -/
@[expose]
def MuValueObject.Hom.symm {U V : MuValueObject (J := J) A k} (F : MuValueObject.Hom 𝕂 U V) :
    MuValueObject.Hom 𝕂 V U where
  toEquiv := F.toEquiv.symm
  definable := ValueCat.definable_symm F.toEquiv F.definable
  everywhere := everywhere_symm F.toEquiv F.everywhere
  generic := by
    have := h.ordered
    obtain ⟨NF, hNFd, hNFs, hNF⟩ := F.generic
    choose B hBd hBs hB using fun t : Fin U.tags => h.boundary (U.isDefinable t)
    let img (t : Fin U.tags) (t' : Fin V.tags) : Set (Fin k → SignedValueGroup O) :=
      imageSet (sliceEquiv F t t') ((NF t ∪ B t) ∩ sliceSource F t t')
    have hsrc (t : Fin U.tags) (t' : Fin V.tags) :
        A.Definable J ((NF t ∪ B t) ∩ sliceSource F t t') :=
      ((hNFd t).union (hBd t)).inter (sliceSource_definable F t t')
    have himgd (t : Fin U.tags) (t' : Fin V.tags) : A.Definable J (img t t') :=
      imageSet_definable _ (sliceEquiv_graph F t t') (hsrc t t')
    have himgs (t : Fin U.tags) (t' : Fin V.tags) : GammaDimLT O (img t t') k :=
      h.image (sliceSource_definable F t t') (sliceTarget_definable F t t') _
        (sliceEquiv_graph F t t') (hsrc t t')
        ((h.union (hNFd t) (hBd t) (hNFs t) (hBs t)).mono inter_subset_left)
    refine ⟨fun t' => ⋃ t, img t t', fun t' => definable_iUnion_of_finite fun t => himgd t t',
      fun t' => h.iUnion (fun t => himgd t t') (fun t => himgs t t'), fun q hq => ?_⟩
    have hFp : F.toEquiv (F.toEquiv.symm q) = q := Equiv.apply_symm_apply _ _
    have key : ∀ (t : Fin U.tags) (α : Fin k → SignedValueGroup O) (hα : α ∈ U.piece t),
        F.toEquiv ⟨t, α, hα⟩ = q → α ∈ NF t ∪ B t → q.2.val ∈ ⋃ t, img t q.1 := by
      intro t α hα hF hh
      refine mem_iUnion.mpr ⟨t, ⟨α, hα, q.2.val, q.2.property, hF⟩,
        ⟨hh, hα, q.2.val, q.2.property, hF⟩, ?_⟩
      change (F.toEquiv ⟨t, α, hα⟩).2.val = q.2.val
      rw [hF]
    have hnot : (F.toEquiv.symm q).2.val ∉ NF (F.toEquiv.symm q).1 ∪ B (F.toEquiv.symm q).1 :=
      fun hh => hq (key _ _ (F.toEquiv.symm q).2.property hFp hh)
    have hint : (F.toEquiv.symm q).2.val ∈ intΓ (U.piece (F.toEquiv.symm q).1) := by
      rcases hB _ (F.toEquiv.symm q).2.property with hh | hh
      · exact hh
      · exact absurd (Or.inr hh) hnot
    obtain ⟨D, s, hD, hs, hform⟩ := hNF (F.toEquiv.symm q) fun hh => hnot (Or.inl hh)
    have hdet : D.det ≠ 0 := by
      intro h0
      rw [h0, sign_zero] at hs
      rcases signUnit_cases s with rfl | rfl <;> exact absurd hs (by decide)
    have hDs := HasLinearPartAt.symm hdet hD hint
    rw [hFp] at hDs
    refine ⟨D⁻¹, s, hDs, by rw [sign_det_inv hdet]; exact hs, ?_⟩
    change U.data.formAt (F.toEquiv.symm q) = V.data.formAt (F.toEquiv (F.toEquiv.symm q)) *
      valueJacobian O (F.toEquiv.symm q).2.val (F.toEquiv (F.toEquiv.symm q)).2.val * (s, 1)
      at hform
    rw [hFp] at hform
    rw [hform, valueJacobian_swap (F.toEquiv.symm q).2.val q.2.val]
    have hss : ((s, (1 : O.ValueGroupˣ)) : SignedValueGroup O) * (s, 1) = 1 :=
      Prod.ext (by rcases signUnit_cases s with rfl | rfl <;> rfl) (mul_one 1)
    have hcancel : V.data.formAt q = V.data.formAt q *
        (valueJacobian O (F.toEquiv.symm q).2.val q.2.val *
          (valueJacobian O (F.toEquiv.symm q).2.val q.2.val)⁻¹) *
        (((s, (1 : O.ValueGroupˣ)) : SignedValueGroup O) * (s, 1)) := by
      rw [mul_inv_cancel, hss, mul_one, mul_one]
    exact hcancel.trans (by ac_rfl)

end Closure

/-! ### The groupoids `μΓ[k]` and `μΓ^c[k]` -/

variable (A) in
/-- **Definition 3.14**, as a category: an object of `μΓ[k]` (`MuValueObject`). The parameter
`E` is the field of exponents of the linear parts of the morphisms. -/
@[nolint unusedArguments]
structure MuGammaCat (E : Type*) (k : ℕ) where
  /-- The object of `μΓ[k]`. -/
  obj : MuValueObject (J := J) A k

section Groupoid

variable [IsStrictOrderedRing 𝕂] [hin : Fact (MuGammaInputs (J := J) A 𝕂)] {k : ℕ}

/-- **Remark 3.5 for `μΓ[k]`: it is a groupoid**, with the identities, composites and inverses of
the morphisms of Definition 3.14. The category laws are those of bijections. -/
instance MuGammaCat.instGroupoid : Groupoid (MuGammaCat (J := J) A 𝕂 k) where
  Hom U V := MuValueObject.Hom 𝕂 U.obj V.obj
  id U := MuValueObject.Hom.refl U.obj
  comp F G := MuValueObject.Hom.trans hin.out F G
  inv F := MuValueObject.Hom.symm hin.out F
  id_comp F := ValueFormedSet.Hom.ext_toEquiv (Equiv.refl_trans F.toEquiv)
  comp_id F := ValueFormedSet.Hom.ext_toEquiv (Equiv.trans_refl F.toEquiv)
  assoc F G H := ValueFormedSet.Hom.ext_toEquiv (Equiv.trans_assoc F.toEquiv G.toEquiv H.toEquiv)
  inv_comp F := ValueFormedSet.Hom.ext_toEquiv (Equiv.symm_trans_self F.toEquiv)
  comp_inv F := ValueFormedSet.Hom.ext_toEquiv (Equiv.self_trans_symm F.toEquiv)

/-- Two objects are isomorphic in the groupoid `μΓ[k]` exactly when they are isomorphic in the
sense of Definition 3.14. -/
theorem MuGammaCat.nonempty_iso_iff (U V : MuGammaCat (J := J) A 𝕂 k) :
    Nonempty (U ≅ V) ↔ MuValueObject.Isomorphic 𝕂 U.obj V.obj := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom⟩
  · rintro ⟨e⟩
    exact ⟨(Groupoid.isoEquivHom U V).symm e⟩

variable (A 𝕂) in
/-- The objects of `μΓ^c[k]` among those of `μΓ[k]`: the finite ones. -/
def MuGammaCat.finite (k : ℕ) : ObjectProperty (MuGammaCat (J := J) A 𝕂 k) :=
  fun U => U.obj.IsFinite

variable (A 𝕂) in
/-- **Definition 3.14**, the category `μΓ^c[k]`: the full subcategory of `μΓ[k]` of the finite
objects. -/
abbrev MuGammaCatFinite (k : ℕ) := (MuGammaCat.finite (J := J) A 𝕂 k).FullSubcategory

/-- **Remark 3.5 for `μΓ^c[k]`: it is a groupoid**, as a full subcategory of the groupoid
`μΓ[k]`. -/
instance MuGammaCatFinite.instGroupoid : Groupoid (MuGammaCatFinite (J := J) A 𝕂 k) :=
  inferInstanceAs (Groupoid (InducedCategory (MuGammaCat (J := J) A 𝕂 k)
    ObjectProperty.FullSubcategory.obj))

/-- Two objects are isomorphic in `μΓ^c[k]` exactly when they are in the sense of
Definition 3.14. -/
theorem MuGammaCatFinite.nonempty_iso_iff (U V : MuGammaCatFinite (J := J) A 𝕂 k) :
    Nonempty (U ≅ V) ↔ MuValueObject.Isomorphic 𝕂 U.obj.obj V.obj.obj :=
  ((MuGammaCat.finite (J := J) A 𝕂 k).fullyFaithfulι.isoEquiv.nonempty_congr).trans
    (MuGammaCat.nonempty_iso_iff _ _)

end Groupoid

end IntegrationTCVF.Section3
