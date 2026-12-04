module

public import TCVFSection3.Semirings

/-!
# Slices of an isomorphism of `μΓ`

An isomorphism `F : (I, ω) → (J, σ)` of `μΓ[k]` (Definition 3.14) is a bijection between tagged
families of sets in `Γ^k`. For a tag `t` of the source and a tag `t'` of the target, the points of
the piece `I_t` sent into the piece `J_{t'}` form the slice `sliceSource F t t'`; `F` restricts to
a bijection `sliceEquiv F t t'` onto the slice `sliceTarget F t t'` of `J_{t'}`. The slices of
`I_t` partition it, as do those of `J_{t'}`; slices, the graph of `sliceEquiv` and the restricted
volume forms are definable, and the restrictions satisfy the identities of Definition 3.14
(`sliceEquiv_everywhere`, `sliceEquiv_generic`).
-/

public section

noncomputable section

namespace IntegrationTCVF.Section3

open GeneralizedEuler.Section2 GeneralizedEuler.Section4 FirstOrder Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {O : ValuationSubring K}
  {J : Language} [J.Structure (SignedValueGroup O)] {A : Set (SignedValueGroup O)}
  {𝕂 : Type*} [Field 𝕂] [LinearOrder 𝕂] [Module 𝕂 (Additive O.ValueGroupˣ)]
  {k : ℕ} {U V : MuValueObject (J := J) A k} (F : MuValueObject.Hom 𝕂 U V)

omit [LinearOrder K] [IsStrictOrderedRing K]

/-- The points of the piece `I_t` sent by `F` into the piece `J_{t'}`. -/
@[expose]
def sliceSource (t : Fin U.tags) (t' : Fin V.tags) : Set (Fin k → SignedValueGroup O) :=
  {α | ∃ (h : α ∈ U.piece t) (β : Fin k → SignedValueGroup O) (h' : β ∈ V.piece t'),
    F.toEquiv ⟨t, α, h⟩ = ⟨t', β, h'⟩}

/-- The points of the piece `J_{t'}` coming from the piece `I_t`. -/
@[expose]
def sliceTarget (t : Fin U.tags) (t' : Fin V.tags) : Set (Fin k → SignedValueGroup O) :=
  {β | ∃ (h' : β ∈ V.piece t') (α : Fin k → SignedValueGroup O) (h : α ∈ U.piece t),
    F.toEquiv ⟨t, α, h⟩ = ⟨t', β, h'⟩}

theorem sliceSource_value {t : Fin U.tags} {t' : Fin V.tags} (x : sliceSource F t t') :
    (F.toEquiv ⟨t, x.val, x.property.1⟩).1 = t' ∧
      (F.toEquiv ⟨t, x.val, x.property.1⟩).2.val ∈ sliceTarget F t t' := by
  obtain ⟨h, β, h', heq⟩ := x.property
  rw [heq]
  exact ⟨rfl, h', x.val, h, heq⟩

theorem sliceTarget_value {t : Fin U.tags} {t' : Fin V.tags} (y : sliceTarget F t t') :
    (F.toEquiv.symm ⟨t', y.val, y.property.1⟩).1 = t ∧
      (F.toEquiv.symm ⟨t', y.val, y.property.1⟩).2.val ∈ sliceSource F t t' := by
  obtain ⟨h', α, h, heq⟩ := y.property
  have : F.toEquiv.symm ⟨t', y.val, y.property.1⟩ = ⟨t, α, h⟩ := by
    rw [← heq, Equiv.symm_apply_apply]
  rw [this]
  exact ⟨rfl, h, y.val, h', heq⟩

omit [Field 𝕂] [LinearOrder 𝕂] [Module 𝕂 (Additive O.ValueGroupˣ)] in
/-- A point of a tagged family is determined by its tag and its value. -/
theorem sigma_mk_val_eq {ι : Type*} {P : ι → Set (Fin k → SignedValueGroup O)} (p : Σ j, P j)
    {j : ι} (h1 : p.1 = j) (h2 : p.2.val ∈ P j) : (⟨j, p.2.val, h2⟩ : Σ j, P j) = p := by
  obtain ⟨j', v, hv⟩ := p
  subst h1
  rfl

/-- `F` maps the source slice onto the target slice. -/
@[expose]
def sliceEquiv (t : Fin U.tags) (t' : Fin V.tags) : sliceSource F t t' ≃ sliceTarget F t t' where
  toFun x := ⟨(F.toEquiv ⟨t, x.val, x.property.1⟩).2.val, (sliceSource_value F x).2⟩
  invFun y := ⟨(F.toEquiv.symm ⟨t', y.val, y.property.1⟩).2.val, (sliceTarget_value F y).2⟩
  left_inv x := by
    apply Subtype.ext
    have hp := sigma_mk_val_eq (F.toEquiv ⟨t, x.val, x.property.1⟩) (sliceSource_value F x).1
      (sliceSource_value F x).2.1
    change (F.toEquiv.symm ⟨t', (F.toEquiv ⟨t, x.val, x.property.1⟩).2.val, _⟩).2.val = x.val
    rw [hp, Equiv.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    have hq := sigma_mk_val_eq (F.toEquiv.symm ⟨t', y.val, y.property.1⟩) (sliceTarget_value F y).1
      (sliceTarget_value F y).2.1
    change (F.toEquiv ⟨t, (F.toEquiv.symm ⟨t', y.val, y.property.1⟩).2.val, _⟩).2.val = y.val
    rw [hq, Equiv.apply_symm_apply]

/-- The image of a point of a source slice under `F`. -/
theorem sliceEquiv_spec {t : Fin U.tags} {t' : Fin V.tags} (x : sliceSource F t t') :
    F.toEquiv ⟨t, x.val, x.property.1⟩ =
      ⟨t', (sliceEquiv F t t' x).val, (sliceEquiv F t t' x).property.1⟩ :=
  (sigma_mk_val_eq _ (sliceSource_value F x).1 _).symm

/-- The source slices of a piece partition it. -/
theorem sliceSource_cover (t : Fin U.tags) : (⋃ t', sliceSource F t t') = U.piece t := by
  apply Subset.antisymm
  · exact iUnion_subset fun t' α hα => hα.1
  · intro α hα
    refine mem_iUnion.mpr ⟨(F.toEquiv ⟨t, α, hα⟩).1, hα, (F.toEquiv ⟨t, α, hα⟩).2.val,
      (F.toEquiv ⟨t, α, hα⟩).2.property, rfl⟩

theorem sliceSource_disjoint (t : Fin U.tags) :
    Pairwise fun t₁ t₂ => Disjoint (sliceSource F t t₁) (sliceSource F t t₂) := by
  intro t₁ t₂ hne
  refine Set.disjoint_left.mpr fun α h₁ h₂ => hne ?_
  obtain ⟨h, β, h', heq⟩ := h₁
  obtain ⟨g, γ, g', geq⟩ := h₂
  have := congrArg Sigma.fst (heq.symm.trans geq)
  exact this

/-- The target slices of a piece partition it. -/
theorem sliceTarget_cover (t' : Fin V.tags) : (⋃ t, sliceTarget F t t') = V.piece t' := by
  apply Subset.antisymm
  · exact iUnion_subset fun t β hβ => hβ.1
  · intro β hβ
    let p := F.toEquiv.symm ⟨t', β, hβ⟩
    refine mem_iUnion.mpr ⟨p.1, hβ, p.2.val, p.2.property, ?_⟩
    change F.toEquiv p = _
    exact Equiv.apply_symm_apply _ _

theorem sliceTarget_disjoint (t' : Fin V.tags) :
    Pairwise fun t₁ t₂ => Disjoint (sliceTarget F t₁ t') (sliceTarget F t₂ t') := by
  intro t₁ t₂ hne
  refine Set.disjoint_left.mpr fun β h₁ h₂ => hne ?_
  obtain ⟨h', α, h, heq⟩ := h₁
  obtain ⟨g', γ, g, geq⟩ := h₂
  have e1 : F.toEquiv.symm ⟨t', β, h'⟩ = ⟨t₁, α, h⟩ := by rw [← heq, Equiv.symm_apply_apply]
  have e2 : F.toEquiv.symm ⟨t', β, g'⟩ = ⟨t₂, γ, g⟩ := by rw [← geq, Equiv.symm_apply_apply]
  exact congrArg Sigma.fst (e1.symm.trans e2)

/-! ### Definability -/

/-- The graph of the slice bijection is the definable slice graph of `F`. -/
theorem sliceEquiv_graph (t : Fin U.tags) (t' : Fin V.tags) :
    A.Definable J {w : Fin k ⊕ Fin k → SignedValueGroup O |
      ∃ x : sliceSource F t t', x.val = w ∘ Sum.inl ∧ (sliceEquiv F t t' x).val = w ∘ Sum.inr} := by
  convert F.definable t t' using 1
  ext w
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨⟨x.val, x.property.1⟩, hx, ⟨(sliceEquiv F t t' x).val,
      (sliceEquiv F t t' x).property.1⟩, hy, sliceEquiv_spec F x⟩
  · rintro ⟨⟨α, h⟩, hα, ⟨β, h'⟩, hβ, heq⟩
    let x : sliceSource F t t' := ⟨α, h, β, h', heq⟩
    refine ⟨x, hα, ?_⟩
    have : (sliceEquiv F t t' x).val = β := by
      change (F.toEquiv ⟨t, α, _⟩).2.val = β
      rw [heq]
    rw [this]
    exact hβ

theorem sliceSource_definable (t : Fin U.tags) (t' : Fin V.tags) :
    A.Definable J (sliceSource F t t') := by
  have h := Definable.exists_of_finite (β := Fin k) (sliceEquiv_graph F t t')
  convert h using 1
  ext α
  constructor
  · intro hα
    let x : sliceSource F t t' := ⟨α, hα⟩
    exact ⟨(sliceEquiv F t t' x).val, x, rfl, rfl⟩
  · rintro ⟨u, x, hx, _⟩
    have : x.val = α := hx
    rw [← this]
    exact x.property

theorem sliceTarget_definable (t : Fin U.tags) (t' : Fin V.tags) :
    A.Definable J (sliceTarget F t t') := by
  have h := Definable.exists_of_finite (β := Fin k)
    ((sliceEquiv_graph F t t').preimage_comp (Sum.swap : Fin k ⊕ Fin k → Fin k ⊕ Fin k))
  convert h using 1
  ext β
  constructor
  · intro hβ
    let y : sliceTarget F t t' := ⟨β, hβ⟩
    let x := (sliceEquiv F t t').symm y
    refine ⟨x.val, x, rfl, ?_⟩
    change (sliceEquiv F t t' x).val = β
    rw [Equiv.apply_symm_apply]
  · rintro ⟨u, x, _, hy⟩
    have : (sliceEquiv F t t' x).val = β := hy
    rw [← this]
    exact (sliceEquiv F t t' x).property

/-- The volume form of `I_t` on a source slice. -/
@[expose]
def sliceSourceForm (t : Fin U.tags) (t' : Fin V.tags) (x : sliceSource F t t') :
    SignedValueGroup O :=
  U.form t ⟨x.val, x.property.1⟩

/-- The volume form of `J_{t'}` on a target slice. -/
@[expose]
def sliceTargetForm (t : Fin U.tags) (t' : Fin V.tags) (y : sliceTarget F t t') :
    SignedValueGroup O :=
  V.form t' ⟨y.val, y.property.1⟩

theorem sliceSourceForm_definable (t : Fin U.tags) (t' : Fin V.tags) :
    A.Definable J {v : Fin (k + 1) → SignedValueGroup O |
      ∃ x : sliceSource F t t', x.val = Fin.init v ∧ v (Fin.last k) = sliceSourceForm F t t' x} := by
  convert (U.form_definable t).inter
    ((sliceSource_definable F t t').preimage_comp Fin.castSucc) using 1
  ext v
  constructor
  · rintro ⟨x, hx, hv⟩
    exact ⟨⟨⟨x.val, x.property.1⟩, hx, hv⟩,
      (show Fin.init v ∈ sliceSource F t t' from hx ▸ x.property)⟩
  · rintro ⟨⟨x, hx, hv⟩, hs⟩
    have hs' : Fin.init v ∈ sliceSource F t t' := hs
    refine ⟨⟨x.val, hx ▸ hs'⟩, hx, hv⟩

theorem sliceTargetForm_definable (t : Fin U.tags) (t' : Fin V.tags) :
    A.Definable J {v : Fin (k + 1) → SignedValueGroup O |
      ∃ y : sliceTarget F t t', y.val = Fin.init v ∧ v (Fin.last k) = sliceTargetForm F t t' y} := by
  convert (V.form_definable t').inter
    ((sliceTarget_definable F t t').preimage_comp Fin.castSucc) using 1
  ext v
  constructor
  · rintro ⟨y, hy, hv⟩
    exact ⟨⟨⟨y.val, y.property.1⟩, hy, hv⟩,
      (show Fin.init v ∈ sliceTarget F t t' from hy ▸ y.property)⟩
  · rintro ⟨⟨y, hy, hv⟩, hs⟩
    have hs' : Fin.init v ∈ sliceTarget F t t' := hs
    refine ⟨⟨y.val, hy ▸ hs'⟩, hy, hv⟩

/-! ### The identities of Definition 3.14 on a slice -/

theorem sliceForm_spec {t : Fin U.tags} {t' : Fin V.tags} (x : sliceSource F t t') :
    V.data.formAt (F.toEquiv ⟨t, x.val, x.property.1⟩) =
      sliceTargetForm F t t' (sliceEquiv F t t' x) := by
  rw [sliceEquiv_spec F x]
  rfl

theorem sliceEquiv_everywhere (t : Fin U.tags) (t' : Fin V.tags) (x : sliceSource F t t') :
    (sliceSourceForm F t t' x).2 = (sliceTargetForm F t t' (sliceEquiv F t t' x)).2 *
      (valueJacobian O x.val (sliceEquiv F t t' x).val).2 := by
  have h := F.everywhere ⟨t, x.val, x.property.1⟩
  rw [sliceForm_spec F x] at h
  have hv : (F.toEquiv ⟨t, x.val, x.property.1⟩).2.val = (sliceEquiv F t t' x).val := rfl
  rw [hv] at h
  exact h

/-- The generic identity of Definition 3.14 on a slice: off the exceptional set, the slice
bijection is affine near each point with a linear part whose determinant gives the sign. -/
theorem sliceEquiv_generic {N : Fin U.tags → Set (Fin k → SignedValueGroup O)}
    (hN : ∀ p : U.data.points, p.2.val ∉ N p.1 → ∃ (D : Matrix (Fin k) (Fin k) 𝕂) (s : SignTypeˣ),
      HasLinearPartAt 𝕂 F.toEquiv p D ∧ (s : SignType) = SignType.sign D.det ∧
      U.data.formAt p = V.data.formAt (F.toEquiv p) *
        valueJacobian O p.2.val (F.toEquiv p).2.val * (s, 1))
    (t : Fin U.tags) (t' : Fin V.tags) (x : sliceSource F t t') (hx : x.val ∉ N t) :
    ∃ (M : Matrix (Fin k) (Fin k) 𝕂) (W : Set (Fin k → SignedValueGroup O)),
      @IsOpen _ (@Pi.topologicalSpace (Fin k) _ fun _ => gammaTopology O) W ∧ x.val ∈ W ∧
      ∃ δ : Fin k → Additive O.ValueGroupˣ, (∀ y : sliceSource F t t', y.val ∈ W →
        (∀ j, (y.val j).1 = (x.val j).1) →
        ∀ r, Additive.ofMul ((sliceEquiv F t t' y).val r).2 =
          GeneralizedEuler.Section4.actRows M (fun j => Additive.ofMul (y.val j).2) r + δ r) ∧
      ∃ u : SignTypeˣ, (u : SignType) = SignType.sign M.det ∧
        sliceSourceForm F t t' x = sliceTargetForm F t t' (sliceEquiv F t t' x) *
          valueJacobian O x.val (sliceEquiv F t t' x).val * (u, 1) := by
  obtain ⟨D, s, ⟨W, hW, hxW, δ, hlaw⟩, hs, hform⟩ := hN ⟨t, x.val, x.property.1⟩ hx
  refine ⟨D, W, hW, hxW, δ, fun y hyW hsign r => ?_, s, hs, ?_⟩
  · exact (hlaw ⟨t, y.val, y.property.1⟩ rfl hsign hyW).2.2 r
  · rw [sliceForm_spec F x] at hform
    exact hform

end IntegrationTCVF.Section3
